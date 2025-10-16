import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "master"

package «united-monoids» {
  -- add package configuration options here
}

@[default_target]
lean_lib «UnitedMonoids» {
  -- add library configuration options here
}


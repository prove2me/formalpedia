-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.leOp_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:30.424177+00:00
-- url     : https://prove2.me/submissions/959c69af-1941-49af-b0a4-9ca136c7fc91

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
import Theorems.hex_c6.hex_aa.Thm_Scott1980_Neighborhood_Exercise421_mem_fixedPoint_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution {u : Set (ℕ × ℕ)} (hu : leOp u = u) : u = leRel := by
  ext ⟨n, m⟩
  rw [mem_fixedPoint_iff hu]
  rfl
end Scott1980.Neighborhood.Exercise421

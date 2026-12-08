-- Prove2me | solution 3 for V7.Stage1E03.phaseAGuardsFrom_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:11.323402+00:00
-- url     : https://prove2.me/submissions/a52737fb-209b-401a-9fee-494fd68c9473

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable
theorem solution (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k : ℕ) : phaseAGuardsFrom inst M k 0 = [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phaseAGuardsFrom; try unfold inst; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 2 for V7.Stage1E03.phaseAGuardsFrom_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:52:23.863489+00:00
-- url     : https://prove2.me/submissions/de22f6a1-1de4-49fb-a5f6-18e75232b361

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable
theorem solution (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k : ℕ) : phaseAGuardsFrom inst M k 0 = [] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

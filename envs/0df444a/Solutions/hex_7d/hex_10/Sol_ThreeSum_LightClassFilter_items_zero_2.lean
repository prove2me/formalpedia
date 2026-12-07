-- Prove2me | solution 2 for ThreeSum.LightClassFilter.items_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:05.669602+00:00
-- url     : https://prove2.me/submissions/320a4f1b-3b4c-4a6b-af16-8e9d19f690a6

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_f4.hex_31.Def_Submission_ThreeSum_LightClassFilter
set_option autoImplicit false
open ThreeSum ThreeSum.LightClassFilter
open Light
set_option maxHeartbeats 1200000
theorem solution (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) :
    items x color want scale 0 = [] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

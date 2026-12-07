-- Prove2me | solution 2 for GlobalTheory.PsiBasis.p_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:06.338682+00:00
-- url     : https://prove2.me/submissions/a1418c80-0264-4b71-a48f-ced73bb2c142

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
theorem solution (s : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) ^ s = HahnSeries.single (s : ℤ) 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

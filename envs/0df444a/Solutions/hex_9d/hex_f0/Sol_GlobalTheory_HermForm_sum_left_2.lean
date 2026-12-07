-- Prove2me | solution 2 for GlobalTheory.HermForm.sum_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:11:08.822483+00:00
-- url     : https://prove2.me/submissions/27044d35-01a6-4256-90fb-a6f0b8846bec

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
open GlobalTheory.HermForm
variable {R M N P : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable (h : HermForm R M)
theorem solution {ι : Type*} (s : Finset ι) (f : ι → M) (y : M) :
    h (∑ i ∈ s, f i) y = ∑ i ∈ s, h (f i) y := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega

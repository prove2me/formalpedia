-- Prove2me | solution 3 for GlobalTheory.HermForm.mem_unitaryGroup_iff_isIsometry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:01.116671+00:00
-- url     : https://prove2.me/submissions/235480fe-2c24-473e-8688-f6afee7e9f65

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
variable {h}
theorem solution {g : M ≃ₗ[R] M} :
    g ∈ h.unitaryGroup ↔ h.IsIsometry h g.toLinearMap := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.unitaryGroup; try unfold h.IsIsometry; try unfold g.toLinearMap; first | tauto | simp_all | grind | aesop)

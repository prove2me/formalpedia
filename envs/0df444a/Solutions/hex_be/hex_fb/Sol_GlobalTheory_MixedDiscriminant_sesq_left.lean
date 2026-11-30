-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.sesq_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:51.696926+00:00
-- url     : https://prove2.me/submissions/771a795d-5ac6-4a2f-a551-5db44dac1ad0

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_98.hex_00.Thm_GlobalTheory_MixedDiscriminant_eq_sum_single
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution {F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hF : IsSesq F) (v w : Fin n → ℂ) :
    F v w = ∑ a, v a * F (Pi.single a 1) w := by
  let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => F x w
      map_add' := fun x y => hF.add_left x y w
      map_smul' := fun c x => hF.smul_left c x w }
  change L v = ∑ a, v a * L (Pi.single a 1)
  conv_lhs => rw [eq_sum_single v, map_sum]
  simp
end GlobalTheory.MixedDiscriminant

-- Prove2me | solution 1 for Ad3.GA.CtvP.survV_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:11.639001+00:00
-- url     : https://prove2.me/submissions/fc0234ab-40ae-403b-9494-85d274d197e5

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
import Theorems.hex_74.hex_c0.Thm_Ad3_GA_CtvP_inv_upper
import Theorems.hex_0d.hex_41.Thm_Ad3_GA_CtvP_gV_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
variable {ξ : Fin 2 → ℚ} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
namespace Ad3.GA.CtvP
theorem _root_.solution :
    (Quotient.mk _ (gV hξ0 hξ1) : NQ).out.val 1 0 = 0 ∧
      ((Quotient.mk _ (gV hξ0 hξ1) : NQ).out⁻¹).val 0 0 = ξ 0 ∧
      (Quotient.mk _ (gV hξ0 hξ1) : NQ).out.val 0 0 /
        (Quotient.mk _ (gV hξ0 hξ1) : NQ).out.val 1 1 = ξ 1 := by
  obtain ⟨h10, h00, h11⟩ := gV_out hξ0 hξ1
  refine ⟨h10, ?_, ?_⟩
  · have e := (inv_upper _ h10).2
    rw [h00] at e
    exact (mul_inv_eq_one₀ hξ0).1 e
  · rw [h00, h11]
    field_simp
end Ad3.GA.CtvP

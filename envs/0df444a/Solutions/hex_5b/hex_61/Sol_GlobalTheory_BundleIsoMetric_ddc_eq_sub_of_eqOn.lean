-- Prove2me | solution 1 for GlobalTheory.BundleIsoMetric.ddc_eq_sub_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:14.501156+00:00
-- url     : https://prove2.me/submissions/8fb85b2a-b728-4201-8273-f77c942b000d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoMetric
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.BundleIsoMetric
theorem _root_.solution {U : Set (Pt E g)} (hU : IsOpen U) {u u₁ u₂ : Pt E g → ℝ}
    (h₁ : ContDiffOn ℝ ∞ u₁ U) (h₂ : ContDiffOn ℝ ∞ u₂ U)
    (hu : ∀ Q ∈ U, u Q = u₁ Q - u₂ Q) {P : Pt E g} (hP : P ∈ U) (v w : Pt E g) :
    ddc u P v w = ddc u₁ P v w - ddc u₂ P v w := by
  have hD : ∀ Q ∈ U, fderiv ℝ u Q = fderiv ℝ u₁ Q - fderiv ℝ u₂ Q := by
    intro Q hQ
    have heq : u =ᶠ[𝓝 Q] u₁ - u₂ :=
      Filter.eventually_of_mem (hU.mem_nhds hQ) fun R hR => hu R hR
    rw [heq.fderiv_eq]
    exact fderiv_sub ((h₁.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hQ))
      ((h₂.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hQ))
  have hd₁ : DifferentiableOn ℝ (fun Q => fderiv ℝ u₁ Q) U :=
    (h₁.fderiv_of_isOpen hU (m := 1) (by first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast (WithTop.coe_le_coe.2 (le_top : ((2:ℕ):ℕ∞) ≤ ⊤)) | exact (WithTop.coe_le_coe.2 (ENat.coe_le_top _)))).differentiableOn (by simp)
  have hd₂ : DifferentiableOn ℝ (fun Q => fderiv ℝ u₂ Q) U :=
    (h₂.fderiv_of_isOpen hU (m := 1) (by first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast (WithTop.coe_le_coe.2 (le_top : ((2:ℕ):ℕ∞) ≤ ⊤)) | exact (WithTop.coe_le_coe.2 (ENat.coe_le_top _)))).differentiableOn (by simp)
  have key : ∀ x : Pt E g, fderiv ℝ (fun Q => fderiv ℝ u Q x) P =
      fderiv ℝ (fun Q => fderiv ℝ u₁ Q x) P - fderiv ℝ (fun Q => fderiv ℝ u₂ Q x) P := by
    intro x
    have heq : (fun Q => fderiv ℝ u Q x) =ᶠ[𝓝 P]
        (fun Q => fderiv ℝ u₁ Q x) - (fun Q => fderiv ℝ u₂ Q x) :=
      Filter.eventually_of_mem (hU.mem_nhds hP) fun R hR => by simp [hD R hR]
    rw [heq.fderiv_eq]
    exact fderiv_sub (((hd₁ P hP).differentiableAt (hU.mem_nhds hP)).clm_apply
        (differentiableAt_const x))
      (((hd₂ P hP).differentiableAt (hU.mem_nhds hP)).clm_apply (differentiableAt_const x))
  simp only [ddc, key, ContinuousLinearMap.sub_apply]
  ring
end GlobalTheory.BundleIsoMetric

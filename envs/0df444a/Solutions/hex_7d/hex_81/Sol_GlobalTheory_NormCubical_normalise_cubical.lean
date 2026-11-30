-- Prove2me | solution 1 for GlobalTheory.NormCubical.normalise_cubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:38.458688+00:00
-- url     : https://prove2.me/submissions/c2ea13ec-1dd7-436b-9d9d-f3d21df19742

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
import Theorems.hex_5d.hex_9e.Thm_GlobalTheory_NormCubical_ddc_congr
import Theorems.hex_c6.hex_ea.Thm_GlobalTheory_NormCubical_ddc_sub
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_NormCubical_ddc_comp_clm
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_FlatSmooth_analyticOnNhd_of_differentiableOn
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiableOn
import Theorems.hex_77.hex_66.Thm_GlobalTheory_T_flat_form_mul_pull_zero_section
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_T_log_norm_sq_holomorphic_ddc_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.NormCubical
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (r : E → ℂ), IsMetric B τ (stdLat g) j h → ChernIsFlat B τ h → IsRigidification B r → IsCubicalMetric B τ j r (fun P => h P / (h (zeroSec g P.1) * ‖r P.1‖ ^ 2)) := by
  intro g E _ _ _ B τ hτ j h r hM hC hR
  have hB : IsOpen B := hτ.1
  have hU : IsOpen (cov B g) := hB.prod isOpen_univ
  have hzs : ∀ b ∈ B, zeroSec g b ∈ cov B g := fun b hb => ⟨hb, trivial⟩
  have hrpos : ∀ b ∈ B, 0 < ‖r b‖ ^ 2 := fun b hb => pow_pos (norm_pos_iff.2 (hR.2 b hb)) 2
  have hDpos : ∀ b ∈ B, 0 < h (zeroSec g b) * ‖r b‖ ^ 2 := fun b hb =>
    mul_pos (hM.2.1 _ (hzs b hb)) (hrpos b hb)
  have two_le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hr : ContDiffOn ℝ ∞ (fun b => ‖r b‖ ^ 2) B := by
    have h1 : ContDiffOn ℂ ∞ r B :=
      (GlobalTheory.SCV.analyticOnNhd_of_differentiableOn hB hR.1).contDiffOn hB.uniqueDiffOn
    exact (contDiff_norm_sq ℝ).comp_contDiffOn (h1.restrict_scalars ℝ)
  have hzsm : ContDiff ℝ ∞ (fun P : Pt E g => zeroSec g P.1) :=
    contDiff_fst.prodMk contDiff_const
  have hh0 : ContDiffOn ℝ ∞ (fun P : Pt E g => h (zeroSec g P.1)) (cov B g) :=
    hM.1.comp hzsm.contDiffOn fun P hP => hzs P.1 hP.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hM.1.div (hh0.mul (hr.comp contDiffOn_fst fun P hP => hP.1))
      fun P hP => ne_of_gt (hDpos P.1 hP.1)
  · intro P hP
    exact div_pos (hM.2.1 P hP) (hDpos P.1 hP.1)
  · intro l hl P hP
    show h (transl τ l P) / (h (zeroSec g P.1) * ‖r P.1‖ ^ 2) * ‖j l P‖ ^ 2 =
      h P / (h (zeroSec g P.1) * ‖r P.1‖ ^ 2)
    rw [div_mul_eq_mul_div, hM.2.2 l hl P hP]
  · intro P hP v w
    have hP1 : P.1 ∈ B := hP.1
    let L : Pt E g →L[ℂ] Pt E g :=
      (ContinuousLinearMap.inl ℂ E (Fin g → ℂ)).comp (ContinuousLinearMap.fst ℂ E (Fin g → ℂ))
    have hLQ : ∀ Q : Pt E g, L Q = zeroSec g Q.1 := fun Q => by simp [L, zeroSec]
    have hu1 : ∀ Q ∈ cov B g, ContDiffAt ℝ 2 (fun Q => Real.log (h Q)) Q := fun Q hQ =>
      ((hM.1.contDiffAt (hU.mem_nhds hQ)).log (ne_of_gt (hM.2.1 Q hQ))).of_le two_le
    have hu2 : ContDiffAt ℝ 2 (fun Q : Pt E g => Real.log (h (zeroSec g Q.1))) P := by
      have := (hu1 _ (hzs P.1 hP1)).comp P (hzsm.of_le two_le).contDiffAt
      exact this
    have hu3 : ContDiffAt ℝ 2 (fun Q : Pt E g => Real.log (‖r Q.1‖ ^ 2)) P :=
      (((hr.contDiffAt (hB.mem_nhds hP1)).comp P contDiffAt_fst).log
        (ne_of_gt (hrpos P.1 hP1))).of_le two_le
    have heq : (fun Q => Real.log (h Q / (h (zeroSec g Q.1) * ‖r Q.1‖ ^ 2))) =ᶠ[nhds P]
        fun Q => (Real.log (h Q) - Real.log (h (zeroSec g Q.1))) - Real.log (‖r Q.1‖ ^ 2) := by
      filter_upwards [hU.mem_nhds hP] with Q hQ
      rw [Real.log_div (ne_of_gt (hM.2.1 Q hQ)) (ne_of_gt (hDpos _ hQ.1)),
        Real.log_mul (ne_of_gt (hM.2.1 _ (hzs _ hQ.1))) (ne_of_gt (hrpos _ hQ.1)), sub_sub]
    rw [ddc_congr heq, ddc_sub ((hu1 P hP).sub hu2) hu3, ddc_sub (hu1 P hP) hu2]
    have h3 : ddc (fun Q : Pt E g => Real.log (‖r Q.1‖ ^ 2)) P v w = 0 :=
      GlobalTheory.T.log_norm_sq_holomorphic_ddc_zero (cov B g) (fun Q => r Q.1) hU
        (hR.1.comp differentiableOn_fst fun Q hQ => hQ.1) (fun Q hQ => hR.2 _ hQ.1) P hP v w
    have h2 : ddc (fun Q : Pt E g => Real.log (h (zeroSec g Q.1))) P v w = 0 := by
      have e1 : (fun Q : Pt E g => Real.log (h (zeroSec g Q.1))) =
          fun Q => (fun R => Real.log (h R)) (L Q) := by
        funext Q; rw [hLQ]
      rw [e1, ddc_comp_clm L (u := fun R => Real.log (h R)) (by rw [hLQ]; exact hu1 _ (hzs P.1 hP1)) v w]
      have hc := hC (L P) (by rw [hLQ]; exact hzs P.1 hP1) (L v) (L w)
      have hfz : fderiv ℝ (zeroSec g) P.1 = ContinuousLinearMap.inl ℝ E (Fin g → ℂ) := by
        have : zeroSec g = ⇑(ContinuousLinearMap.inl ℝ E (Fin g → ℂ)) := by
          funext b; simp [zeroSec]
        rw [this, ContinuousLinearMap.fderiv]
      have ev : (⇑(ContinuousLinearMap.inl ℝ E (Fin g → ℂ)) ∘ ![v.1, w.1]) = ![L v, L w] := by
        funext i; fin_cases i <;> simp [hLQ, zeroSec]
      have h0 : om0 τ (zeroSec g P.1) ![L v, L w] = 0 := by
        have h00 := congrArg (fun f => f ![v.1, w.1]) ((GlobalTheory.T.flat_form_mul_pull_zero_section hτ).2 P.1 hP1)
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfz] at h00
        rw [← ev]
        exact h00
      rw [← hLQ P] at h0
      linarith
    rw [h2, h3, sub_zero, sub_zero]
    exact hC P hP v w
  · intro b hb
    show h (zeroSec g b) / (h (zeroSec g b) * ‖r b‖ ^ 2) * ‖r b‖ ^ 2 = 1
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (ne_of_gt (hDpos b hb))]
end GlobalTheory.NormCubical

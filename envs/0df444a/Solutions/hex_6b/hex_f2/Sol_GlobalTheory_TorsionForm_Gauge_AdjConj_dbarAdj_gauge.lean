-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.dbarAdj_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:38.517054+00:00
-- url     : https://prove2.me/submissions/eb29066a-baa6-4fb1-b8ad-5988ae16a091

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
import Theorems.hex_5d.hex_e3.Thm_P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_finset_sum__93b3aa34395c
import Theorems.hex_5c.hex_ec.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_sum_smul_vert
import Theorems.hex_50.hex_1a.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_contr_sum
import Theorems.hex_78.hex_7d.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_sum_sum_sum_sum_comm
import Theorems.hex_96.hex_5e.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_comp_continuousLinearMap
import Theorems.hex_5b.hex_92.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_comp_of_differentiableAt
import Theorems.hex_40.hex_90.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_fderiv_gauge_vert
import Theorems.hex_7d.hex_8a.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_contr_frameMap
import Theorems.hex_4c.hex_1f.Thm_GlobalTheory_ExtFunctor_key
import Theorems.hex_f1.hex_51.Thm_GlobalTheory_T_contDiffOn_frameAt_of_isPeriodMap
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_T_moeb_imaginary_part_transform
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_T_period_map_moebius_denom_unit
import Theorems.hex_70.hex_ad.Thm_GlobalTheory_T_reframe_vertical_derivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
namespace GlobalTheory.TorsionForm.Gauge.AdjConj
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (s : Pt E g → Ext (n + n + g)) (hτ : IsPeriodMap B τ)
    (hτ' : IsPeriodMap B (fun b => moeb γ (τ b))) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hpos : ∀ P ∈ cov B g, 0 < h P) (hs : DifferentiableOn ℝ s (cov B g)) :
    ∀ P ∈ cov B g, dbarAdj τ (fun Q => h (reframe τ γ Q)) (gauge n τ γ s) P =
      frameAt n τ γ P.1 (dbarAdj (fun b => moeb γ (τ b)) h s (reframe τ γ P)) := by
  intro P hP
  have hb : P.1 ∈ B := hP.1
  have hcovOpen : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hRP : reframe τ γ P ∈ cov B g := ⟨hb, trivial⟩
  have hD : IsUnit (den γ (τ P.1)) := GlobalTheory.T.period_map_moebius_denom_unit B τ γ hτ' P.1 hb
  obtain ⟨hRc, hRv⟩ := GlobalTheory.T.reframe_vertical_derivative B τ γ hτ hτ' P hP
  have hA : DifferentiableAt ℝ (fun b => frameAt n τ γ b) P.1 :=
    ((GlobalTheory.T.contDiffOn_frameAt_of_isPeriodMap n B τ γ hτ hτ').contDiffAt (hτ.1.mem_nhds hb)).differentiableAt (by simp)
  have hsR : DifferentiableAt ℝ s (reframe τ γ P) := hs.differentiableAt (hcovOpen.mem_nhds hRP)
  have hu : DifferentiableAt ℝ (fun Q => s (reframe τ γ Q)) P := hsR.comp P (hRc.restrictScalars ℝ)
  have hhR : DifferentiableAt ℝ h (reframe τ γ P) :=
    ((hh.contDiffAt (hcovOpen.mem_nhds hRP)).differentiableAt (by simp))
  have hlog : DifferentiableAt ℝ (fun Q => (Real.log (h Q) : ℂ)) (reframe τ γ P) :=
    Complex.ofRealCLM.differentiableAt.comp _ (hhR.log (hpos _ hRP).ne')

  have hd10g : ∀ a : Fin g, d10 (gauge n τ γ s) P (vert E a) =
      frameAt n τ γ P.1 (d10 (fun Q => s (reframe τ γ Q)) P (vert E a)) := by
    intro a
    have e1 : Complex.I • vert E a = ((0 : E), Complex.I • (Pi.single a 1 : Fin g → ℂ)) := by
      simp [vert]
    simp only [d10, e1]
    rw [vert, fderiv_gauge_vert n τ γ s P hA hu, fderiv_gauge_vert n τ γ s P hA hu]
    simp only [map_smul, map_sub]
  have key : ∀ a, pointDifference (fun Q => h (reframe τ γ Q)) (gauge n τ γ s) P (vert E a) =
      ∑ e, (den γ (τ P.1))⁻¹ a e • frameAt n τ γ P.1 (pointDifference h s (reframe τ γ P) (vert E e)) := by
    intro a
    simp only [pointDifference, hd10g]
    rw [d10_comp_continuousLinearMap s (reframe τ γ) P _ hRc hsR,
      d10_comp_of_differentiableAt (fun Q => (Real.log (h Q) : ℂ)) (reframe τ γ) P _ hRc hlog, hRv, d10_finset_sum', d10_sum_smul_vert]
    simp only [pointDifference, map_sum, map_add, map_smul, Finset.sum_smul, smul_add,
      Finset.sum_add_distrib, smul_smul, gauge, smul_eq_mul]
  have contrΦ : ∀ (c : Fin g) (w : Ext (n + n + g)), contr (dzb n c) (frameAt n τ γ P.1 w) =
      ∑ d, star ((den γ (τ P.1))⁻¹ c d) • frameAt n τ γ P.1 (contr (dzb n d) w) :=
    fun c w => contr_frameMap n _ hD c w
  have hr : ∀ (M : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g),
      star (M.map (fun t => (t.im : ℂ)) i j) = M.map (fun t => (t.im : ℂ)) i j := by
    intro M i j; simp [Complex.conj_ofReal]
  have hsym : (τ P.1).IsSymm := (hτ.2.2 P.1 hb).1
  have hIm := GlobalTheory.T.moeb_imaginary_part_transform γ (τ P.1) hsym hD
  have hY : ∀ e d, imPart (fun b => moeb γ (τ b)) P.1 e d = ∑ a, ∑ c,
      (den γ (τ P.1))⁻¹ a e * imPart τ P.1 a c * star ((den γ (τ P.1))⁻¹ c d) := by
    intro e d
    have e1 : imPart (fun b => moeb γ (τ b)) P.1 e d =
        star (((((den γ (τ P.1))⁻¹)ᴴ * imPart τ P.1) * (den γ (τ P.1))⁻¹) e d) := by
      simp only [imPart]; rw [← hIm, hr]
    have hr' : ∀ i j, star (imPart τ P.1 i j) = imPart τ P.1 i j := hr (τ P.1)
    rw [e1]
    simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star, hr',
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdbar : dbarAdj (fun b => moeb γ (τ b)) h s (reframe τ γ P) =
      -∑ e, ∑ d, (2 * imPart (fun b => moeb γ (τ b)) P.1 e d) •
        contr (dzb n d) (pointDifference h s (reframe τ γ P) (vert E e)) := rfl
  rw [hdbar]
  simp only [dbarAdj, key, contr_sum, contr_smul, contrΦ, hY, map_neg, map_sum, map_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [sum_sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ring
end GlobalTheory.TorsionForm.Gauge.AdjConj

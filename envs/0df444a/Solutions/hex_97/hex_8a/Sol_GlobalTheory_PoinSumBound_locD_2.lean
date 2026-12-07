-- Prove2me | solution 2 for GlobalTheory.PoinSumBound.locD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:35.742246+00:00
-- url     : https://prove2.me/submissions/9d106563-fede-41a0-a0d9-ac6b4f4f36e7

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Theorems.hex_ac.hex_c8.Thm_GlobalTheory_PoinSumBound_sumBall
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_0d.hex_f6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lact_rmul__89f1ed0b782e
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_24.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_bchar_ne
import Theorems.hex_9d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_ne
import Theorems.hex_de.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_isBEq_lact
import Theorems.hex_49.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_isOpenDom
import Theorems.hex_f8.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_isOpen_Bset
import Theorems.hex_8a.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lactDom
import Theorems.hex_0c.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_rmulDom
import Theorems.hex_1c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sq_pow_half
import Theorems.hex_5d.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_subMeanLoc_of
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PoinSumBound
theorem _root_.solution (X : Data E r) (x0 : Frame X.Ψ r) (la : Wt X.Ψ r) (W : Frame X.Ψ r → ℝ≥0∞) (bb : ℝ)
    (F : V (nd X) → ℂ) (P : Frame X.Ψ r → ℂ) (H : HypS X x0 la W bb F P) :
    ∀ x ∈ X.dom, ∃ ε > 0, ∃ u : X.Γ → ℝ, Summable u ∧
      ∀ γ : X.Γ, ∀ y ∈ Metric.ball x ε, ‖P (lact γ.1 y)‖ ≤ u γ := by
  intro x hx
  obtain ⟨ρ0, hρ0, hρ01, CB, hCB, hS'⟩ := sumBall X x0 la W bb F P H
  obtain ⟨-, -, hW, ⟨c, hc, hcW⟩, -, -, -, hP, -⟩ := H
  set b0 := FrameDegreeData.bOf X x with hb0def
  have hb0 : b0 ∈ Bor X.Ψ r := FrameDegreeData.bOf_mem X hx
  have ho : IsOrth X (rmul x b0) := FrameDegreeData.ortho_bOf X hx
  have hx1 : rmul x b0 ∈ X.dom := rmulDom X hb0 hx
  obtain ⟨ε, hε, CA, hCA, hA'⟩ := (subMeanLoc_of (lu_holds (E := E))) r X la ρ0 hρ0 hρ01 _ hx1 ho
  have hcont : Continuous fun y : Frame X.Ψ r => rmul y b0 := by
    refine continuous_pi fun τ => continuous_pi fun a => continuous_pi fun b => ?_
    simp only [rmul, mat, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  obtain ⟨ε1, hε1, h1⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
  obtain ⟨ε2, hε2, h2⟩ := Metric.isOpen_iff.1 (isOpenDom X) x hx
  set x1 := rmul x b0 with hx1def
  set I : X.Γ → ℝ≥0∞ := fun γ => ∫⁻ w in Bset X x1 ρ0,
    ‖P (lact γ.1 (cpt X x1 w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x1 w)) with hIdef
  set K : ℝ≥0∞ := (CA * ENNReal.ofReal (1 / c)) ^ (1 / 2 : ℝ) with hKdef
  have hK : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hCA.ne ENNReal.ofReal_ne_top)
  have hsumfin : ∑' γ, K * I γ ^ (1 / 2 : ℝ) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hK (ne_top_of_le_ne_top hCB.ne (hS' _ hx1 ho))
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun γ => (K * I γ ^ (1 / 2 : ℝ)).toReal / ‖bchar la b0‖,
    (ENNReal.summable_toReal hsumfin).div_const _, fun γ y hy => ?_⟩
  have hyd : y ∈ X.dom := h2 (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hyb : rmul y b0 ∈ Metric.ball x1 ε := h1 (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hA1 := hA' _ (isBEq_lact X la hP γ.2) _ hyb
  have hint : ∫⁻ w in Bset X x1 ρ0, ‖P (lact γ.1 (cpt X x1 w))‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-phla X la (cpt X x1 w))) ≤ ENNReal.ofReal (1 / c) * I γ := by
    rw [hIdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (isOpen_Bset X _ ρ0).measurableSet fun w hw => ?_
    rw [hW.2.2 γ.1 γ.2 _ hw.2]
    have he : ENNReal.ofReal (Real.exp (-phla X la (cpt X x1 w))) ≤
        ENNReal.ofReal (1 / c) * W (cpt X x1 w) := by
      calc ENNReal.ofReal (Real.exp (-phla X la (cpt X x1 w)))
          = ENNReal.ofReal (1 / c) * ENNReal.ofReal (c * Real.exp (-phla X la (cpt X x1 w))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcW _ hw.2) zero_le
    calc ‖P (lact γ.1 (cpt X x1 w))‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x1 w)))
        ≤ ‖P (lact γ.1 (cpt X x1 w))‖ₑ ^ 2 * (ENNReal.ofReal (1 / c) * W (cpt X x1 w)) :=
          mul_le_mul_of_nonneg_left he zero_le
      _ = _ := by ring
  have hB : ‖P (lact γ.1 (rmul y b0))‖ₑ ≤ K * I γ ^ (1 / 2 : ℝ) := by
    have h3 : ‖P (lact γ.1 (rmul y b0))‖ₑ ^ 2 ≤ CA * (ENNReal.ofReal (1 / c) * I γ) :=
      hA1.trans (mul_le_mul_of_nonneg_left hint zero_le)
    calc ‖P (lact γ.1 (rmul y b0))‖ₑ = (‖P (lact γ.1 (rmul y b0))‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          (sq_pow_half _).symm
      _ ≤ (CA * (ENNReal.ofReal (1 / c) * I γ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = _ := by rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have heq : P (lact γ.1 (rmul y b0)) = bchar la b0 * P (lact γ.1 y) := by
    rw [lact_rmul', hP.2 _ (lactDom X γ.2 hyd) b0 hb0]
  have hbn : 0 < ‖bchar la b0‖ := norm_pos_iff.2 (bchar_ne X la hb0)
  rw [le_div_iff₀ hbn, mul_comm, ← norm_mul, ← heq]
  have hfin : K * I γ ^ (1 / 2 : ℝ) ≠ ⊤ := ne_top_of_le_ne_top hsumfin (ENNReal.le_tsum γ)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (by rw [ofReal_norm]; exact hB)
end GlobalTheory.PoinSumBound

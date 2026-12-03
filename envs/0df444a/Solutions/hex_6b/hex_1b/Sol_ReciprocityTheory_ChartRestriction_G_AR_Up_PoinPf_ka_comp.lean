-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.ka_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:18.126419+00:00
-- url     : https://prove2.me/submissions/980947fa-a476-4c13-a89c-289dbf9bd25f

import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Definitions.hex_13.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfH
import Theorems.hex_a3.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_det_near_one
import Theorems.hex_d7.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_det_split
import Theorems.hex_b6.hex_5b.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_cpt__b80e492a86ff
import Theorems.hex_fb.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_pert_entry
import Theorems.hex_90.hex_ad.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_norm_dmin_orth__46eaac73583b
import Theorems.hex_ca.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_isUpq
import Theorems.hex_a7.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cont_lminor
import Theorems.hex_e0.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_det_lowerBlock_eq_conj_minor
import Theorems.hex_63.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_cpt_orth
import Theorems.hex_1a.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_norm_lminor_zero
import Theorems.hex_70.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_weight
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (hx0 : IsOrth X x0) {bb : ℝ} (hbb : 0 ≤ bb) :
    ∃ ρ1 > 0, ∀ x, IsOrth X x → ∀ w : V (nd X), ‖w‖ < ρ1 →
      kaY X x0 bb (cpt X x w) ≤ Real.exp (bb * (3 * X.Ψ.card * Real.log 2)) * kaY X x0 bb x := by
  obtain ⟨η, hη, hdet⟩ := det_near_one X.p0
  have e1 : ∀ᶠ w in 𝓝 (0 : V (nd X)), ∀ τ, ‖lminor (Gw X w τ) (i0 X)‖ < 2 := by
    rw [Filter.eventually_all]; intro τ
    exact (cont_lminor X τ (i0 X)).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_lminor_zero]; norm_num)
  obtain ⟨R1, hR1, hR1b⟩ := Metric.eventually_nhds_iff_ball.1 e1
  refine ⟨min R1 (η / ((r : ℝ) + 1)), lt_min hR1 (by positivity), fun x hx w hw => ?_⟩
  have hwR : w ∈ Metric.ball (0 : V (nd X)) R1 :=
    mem_ball_zero_iff.2 (lt_of_lt_of_le hw (min_le_left _ _))
  have hwη : ((r : ℝ) + 1) * ‖w‖ < η := by
    have := lt_of_lt_of_le hw (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have hterm : ∀ τ, Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ -
      2 * Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖ ≤
        3 * Real.log 2 - 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖ := by
    intro τ
    have hA : Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ ≤ Real.log 2 := by
      rw [dmin_cpt_orth X hx]
      rcases eq_or_lt_of_le (norm_nonneg (lminor (Gw X w τ) (i0 X))) with h0 | h0
      · rw [← h0, Real.log_zero]; exact (Real.log_pos (by norm_num)).le
      · exact Real.log_le_log h0 (hR1b w hwR τ).le
    have hM22 := (sumBd_weight (Mq_isUpq X hx0 hx τ)).1
    have hnorm : ∀ y, ‖lminor (gM X x0 y τ) (i0 X)‖ = ‖(Mq X x0 y τ).toBlocks₂₂.det‖ := fun y => by
      rw [det_lowerBlock_eq_conj_minor, Complex.norm_conj]; rfl
    have hP : 1 / 2 ≤ ‖(((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ *
        (Nw X w τ).toBlocks₁₂ + (Nw X w τ).toBlocks₂₂).det‖ :=
      hdet _ (fun i j => lt_of_le_of_lt (pert_entry X hx0 hx w τ i j) hwη)
    have hpos : 0 < ‖(Mq X x0 x τ).toBlocks₂₂.det‖ := norm_pos_iff.2 hM22
    have hB : Real.log ‖lminor (gM X x0 x τ) (i0 X)‖ - Real.log 2 ≤
        Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖ := by
      rw [hnorm, hnorm, Mq_cpt', det_split _ _ hM22, norm_mul,
        Real.log_mul hpos.ne' (by linarith)]
      have h2 : Real.log (1 / 2) ≤ Real.log ‖(((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ *
          (Nw X w τ).toBlocks₁₂ + (Nw X w τ).toBlocks₂₂).det‖ := Real.log_le_log (by norm_num) hP
      rw [one_div, Real.log_inv] at h2
      linarith
    linarith
  have hrh : rhY X x0 x - 3 * X.Ψ.card * Real.log 2 ≤ rhY X x0 (cpt X x w) := by
    unfold rhY
    simp only [norm_dmin_orth' X hx, Real.log_one, zero_sub]
    have hs : ∑ τ, (Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ -
        2 * Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖) ≤
          ∑ τ, (3 * Real.log 2 - 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖) :=
      Finset.sum_le_sum fun τ _ => hterm τ
    have e2 : ∑ τ : X.Ψ, (3 * Real.log 2 - 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖) =
        (X.Ψ.card : ℝ) * (3 * Real.log 2) - ∑ τ, 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [Finset.sum_neg_distrib]
    linarith
  unfold kaY
  calc Real.exp (-bb * rhY X x0 (cpt X x w))
      ≤ Real.exp (-bb * (rhY X x0 x - 3 * X.Ψ.card * Real.log 2)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hrh hbb
        linarith
    _ = Real.exp (bb * (3 * X.Ψ.card * Real.log 2)) * Real.exp (-bb * rhY X x0 x) := by
        rw [← Real.exp_add]; congr 1; ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf

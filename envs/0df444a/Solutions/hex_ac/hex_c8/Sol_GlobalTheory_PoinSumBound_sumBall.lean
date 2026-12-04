-- Prove2me | solution 1 for GlobalTheory.PoinSumBound.sumBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:20:11.460291+00:00
-- url     : https://prove2.me/submissions/e086b61d-cc5f-432a-b956-b6c9bed9e791

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Theorems.hex_b5.hex_f1.Thm_GlobalTheory_PoinSumBound_kaSum_of
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_7f.hex_3a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cont_cpt__b03189f8567d
import Theorems.hex_f8.hex_32.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_meas_densF__ab7e151b76c5
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_b7.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_dmin_ne
import Theorems.hex_1e.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_lact
import Theorems.hex_2a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_isOrth_lact
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_a7.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cont_lminor
import Theorems.hex_63.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_cpt_orth
import Theorems.hex_0b.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_ne
import Theorems.hex_f8.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_isOpen_Bset
import Theorems.hex_d5.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_half
import Theorems.hex_6b.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_ka_comp
import Theorems.hex_1a.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_norm_lminor_zero
import Theorems.hex_2b.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_psiF_int
import Theorems.hex_5f.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_psiF_meas
import Theorems.hex_06.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_psiF_mul
import Theorems.hex_88.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_psiF_rmul
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_9a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_dmin_ne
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ X.dom, IsOrth X x →
      ∑' γ : X.Γ, (∫⁻ w in Bset X x ρ0,
        ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ) ≤ C := by
  obtain ⟨hx0, -, hW, -, ⟨hbbpos, hSB⟩, -, hA, hP, hPF⟩ := H
  classical
  have hbb0 : 0 ≤ bb := hbbpos.le
  obtain ⟨ρ1, hρ1, hcomp⟩ := ka_comp X hx0 hbb0
  have e2 : ∀ᶠ w in 𝓝 (0 : V (nd X)), ∀ τ, ∀ i : Fin r, ‖lminor (Gw X w τ) i.castSucc‖ < 2 := by
    rw [Filter.eventually_all]; intro τ; rw [Filter.eventually_all]; intro i
    exact (cont_lminor X τ _).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_lminor_zero]; norm_num)
  obtain ⟨R2, hR2, hR2b⟩ := Metric.eventually_nhds_iff_ball.1 e2
  set ρ0 := min (min ρ1 R2) 1 with hρ0
  have hρ0pos : 0 < ρ0 := lt_min (lt_min hρ1 hR2) one_pos
  obtain ⟨C2, hC2, hsum⟩ := kaSum_of X hx0 hSB
  set K := Real.exp (bb * (3 * X.Ψ.card * Real.log 2)) with hK
  set cd : ℝ := ∏ _τ : X.Ψ, ∏ _i : Fin r, (1 / 4 : ℝ) with hcd
  have hcd0 : 0 < cd := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by norm_num
  set Nn := ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) ∂muF X x0 with hNn
  set c0 : ℝ≥0∞ := ENNReal.ofReal K * ENNReal.ofReal (1 / cd) * Nn with hc0
  have hc0t : c0 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hA.ne
  have hψm := psiF_meas X x0 bb hP hW
  have hψB := psiF_rmul X hx0 bb hP hW
  refine ⟨ρ0, hρ0pos, min_le_right _ _, c0 ^ (1 / 2 : ℝ) * C2,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hc0t) hC2, fun x hx hxo => ?_⟩
  have hI : ∀ γ : X.Γ, ∫⁻ w in Bset X x ρ0,
      ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) ≤
        c0 * ENNReal.ofReal (kaY X x0 bb (lact γ.1 x)) := by
    intro γ
    set x' := lact γ.1 x with hx'
    have hx'o : IsOrth X x' := PairUnfoldPf.isOrth_lact X γ.2 hxo
    have hcptl : ∀ w, lact γ.1 (cpt X x w) = cpt X x' w := fun w =>
      (PairUnfoldPf.cpt_lact X γ.1 x w).symm
    simp only [hcptl]
    have hdom : ∀ w ∈ Bset X x ρ0, cpt X x' w ∈ X.dom := fun w hw => by
      rw [← hcptl]; exact (PairUnfoldPf.lact_mem_dom_iff X γ.2 _).2 hw.2
    set A := ENNReal.ofReal K * ENNReal.ofReal (kaY X x0 bb x') * ENNReal.ofReal (1 / cd) with hAdef
    have hpt : ∀ w ∈ Bset X x ρ0, ‖P (cpt X x' w)‖ₑ ^ 2 * W (cpt X x' w) ≤
        A * (ENNReal.ofReal (densF X x' w) * psiF X x0 bb P W (cpt X x' w)) := by
      intro w hw
      have hyd := hdom w hw
      have hw1 : ‖w‖ < ρ1 := lt_of_lt_of_le hw.1 ((min_le_left _ _).trans (min_le_left _ _))
      have hw2 : w ∈ Metric.ball (0 : V (nd X)) R2 :=
        mem_ball_zero_iff.2 (lt_of_lt_of_le hw.1 ((min_le_left _ _).trans (min_le_right _ _)))
      have hka := hcomp x' hx'o w hw1
      have hdens : cd ≤ densF X x' w := by
        unfold densF
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun τ _ =>
          Finset.prod_le_prod (fun _ _ => by norm_num) fun i _ => ?_
        rw [dmin_cpt_orth X hx'o]
        have h0 : 0 < ‖lminor (Gw X w τ) i.castSucc‖ := by
          rw [← dmin_cpt_orth X hx'o]; exact norm_pos_iff.2 (dmin_ne X hyd τ _)
        have h2 := hR2b w hw2 τ i
        rw [zpow_neg, zpow_ofNat, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le h2.le 2)
      have hden : 1 ≤ ENNReal.ofReal (1 / cd) * ENNReal.ofReal (densF X x' w) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div_mul_eq_div, le_div_iff₀ hcd0]
        linarith
      have hkk : ENNReal.ofReal (kaY X x0 bb (cpt X x' w)) ≤
          ENNReal.ofReal K * ENNReal.ofReal (kaY X x0 bb x') := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact ENNReal.ofReal_le_ofReal hka
      rw [← psiF_mul X x0 bb P W hyd]
      calc psiF X x0 bb P W (cpt X x' w) * ENNReal.ofReal (kaY X x0 bb (cpt X x' w))
          ≤ psiF X x0 bb P W (cpt X x' w) * (ENNReal.ofReal K * ENNReal.ofReal (kaY X x0 bb x')) :=
            mul_le_mul_of_nonneg_left hkk zero_le
        _ = psiF X x0 bb P W (cpt X x' w) * (ENNReal.ofReal K * ENNReal.ofReal (kaY X x0 bb x')) * 1 :=
            (mul_one _).symm
        _ ≤ psiF X x0 bb P W (cpt X x' w) * (ENNReal.ofReal K * ENNReal.ofReal (kaY X x0 bb x')) *
              (ENNReal.ofReal (1 / cd) * ENNReal.ofReal (densF X x' w)) :=
            mul_le_mul_of_nonneg_left hden zero_le
        _ = A * (ENNReal.ofReal (densF X x' w) * psiF X x0 bb P W (cpt X x' w)) := by
            rw [hAdef]; ring
    have hsub : Bset X x ρ0 ⊆ OmF X x' := fun w hw => hdom w hw
    have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    calc ∫⁻ w in Bset X x ρ0, ‖P (cpt X x' w)‖ₑ ^ 2 * W (cpt X x' w)
        ≤ ∫⁻ w in Bset X x ρ0, A * (ENNReal.ofReal (densF X x' w) * psiF X x0 bb P W (cpt X x' w)) :=
          setLIntegral_mono' (isOpen_Bset X x ρ0).measurableSet hpt
      _ = A * ∫⁻ w in Bset X x ρ0, ENNReal.ofReal (densF X x' w) * psiF X x0 bb P W (cpt X x' w) :=
          lintegral_const_mul' _ _ hAt
      _ ≤ A * ∫⁻ w in OmF X x', ENNReal.ofReal (densF X x' w) * psiF X x0 bb P W (cpt X x' w) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
      _ = A * ∫⁻ w, psiF X x0 bb P W (cpt X x' w) ∂muF X x' := by
          have hm : Measurable fun w => psiF X x0 bb P W (cpt X x' w) :=
            hψm.comp (cont_cpt' X x').measurable
          rw [muF, lintegral_withDensity_eq_lintegral_mul _ (meas_densF' X x') hm]
          rfl
      _ = A * Nn := by
          rw [measInv_holds r X x' x0 hx'o hx0 _ hψm hψB, psiF_int X hx0 bb hPF]
      _ = c0 * ENNReal.ofReal (kaY X x0 bb x') := by rw [hAdef, hc0]; ring
  calc ∑' γ : X.Γ, (∫⁻ w in Bset X x ρ0,
        ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ)
      ≤ ∑' γ : X.Γ, (c0 * ENNReal.ofReal (kaY X x0 bb (lact γ.1 x))) ^ (1 / 2 : ℝ) :=
        ENNReal.tsum_le_tsum fun γ => ENNReal.rpow_le_rpow (hI γ) (by norm_num)
    _ = ∑' γ : X.Γ, c0 ^ (1 / 2 : ℝ) * ENNReal.ofReal (kaY X x0 (bb / 2) (lact γ.1 x)) :=
        tsum_congr fun γ => by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), kaY_half]
    _ = c0 ^ (1 / 2 : ℝ) * ∑' γ : X.Γ, ENNReal.ofReal (kaY X x0 (bb / 2) (lact γ.1 x)) :=
        ENNReal.tsum_mul_left
    _ ≤ c0 ^ (1 / 2 : ℝ) * C2 := mul_le_mul_of_nonneg_left (hsum x hxo) zero_le
end GlobalTheory.PoinSumBound

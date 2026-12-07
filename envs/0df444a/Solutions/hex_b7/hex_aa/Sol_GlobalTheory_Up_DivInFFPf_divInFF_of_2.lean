-- Prove2me | solution 2 for GlobalTheory.Up.DivInFFPf.divInFF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:54:27.593027+00:00
-- url     : https://prove2.me/submissions/ef65f0eb-520b-4089-904e-ad4684ed140e

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralFundSetInterLe
import Definitions.hex_39.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralBallLtTopOfLocalInverse
import Definitions.hex_18.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsOpenSaturation
import Definitions.hex_0e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OfRealRpowNegLe
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Theorems.hex_b1.hex_88.Thm_GlobalTheory_Up_DivInFFPf_muF_lt_top
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_Up_DivInFFPf_ae_exists_ne
import Theorems.hex_d7.hex_41.Thm_GlobalTheory_Up_DivInFFPf_phi_of_mem
import Theorems.hex_1e.hex_33.Thm_GlobalTheory_Up_DivInFFPf_measurable_phi
import Theorems.hex_44.hex_f8.Thm_GlobalTheory_Up_DivInFFPf_phi_inv
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_Up_DivInFFPf_sum_pnorm_pos
import Theorems.hex_d0.hex_6e.Thm_GlobalTheory_Up_DivInFFPf_phi_eq
import Theorems.hex_7e.hex_9f.Thm_GlobalTheory_Up_DivInFFPf_local_int
import Theorems.hex_c4.hex_9d.Thm_GlobalTheory_Up_DivInFFPf_real_bound
import Theorems.hex_9a.hex_63.Thm_GlobalTheory_ChartChange_chart_change
import Theorems.hex_40.hex_b1.Thm_GlobalTheory_SatOpen_isOpen_saturation
import Theorems.hex_33.hex_e7.Thm_GlobalTheory_Unfold_lintegral_fundSet_inter_le
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_Up_pnorm_sq_eq_exp
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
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
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.DivInFFPf
open Filter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa)
namespace GlobalTheory.Up.DivInFFPf
theorem _root_.solution :
    (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) →
      MeasInvStatement (E := E) → GlobalTheory.Up.DivInFF (E := E) := by
  intro hN hM r X Xa Fl hfin x0 ho FF hF f g hf hg hfi ⟨C, hC⟩ hvan
  have h2 := Xa.n_ge
  have hT := Xa.T_ge
  have hnT : nd X ≤ Xa.T := by nlinarith
  have hT1 : 1 ≤ Xa.T := by omega
  have hh : X.IsSec (Xa.Fp + Xa.T • Xa.L) (fun x => f x - g x) :=
    ⟨hf.1.sub hg.1, fun x hx b hb => by simp only [hf.2.1 x hx b hb, hg.2.1 x hx b hb, mul_sub],
      fun γ hγ x hx => by simp only [hf.2.2 γ hγ x hx, hg.2.2 γ hγ x hx, mul_sub]⟩
  set φ := phi Xa Fl Xa.T (fun x => f x - g x) with hφ
  have hφm : Measurable φ := measurable_phi Xa Fl _ hh
  have hφi := phi_inv Xa Fl hN.1 hN.2.1 _ hh
  have hφB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul x b) = φ x := fun x hx b hb => by
    have h := hφi 1 X.Γ.one_mem x hx b hb
    rwa [FundSetPf.lact_one] at h
  have hloc : ∀ j, ∃ U : Set (Frame X.Ψ r), IsOpen U ∧ Fl.xs j ∈ U ∧
      (∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U) ∧
      ∫⁻ z in FF ∩ cpt X x0 ⁻¹' U, φ (cpt X x0 z) ∂muF X x0 < ⊤ := by
    intro j
    obtain ⟨ρ, hρ, hint⟩ := hvan j
    rw [Nat.cast_sub hnT, sub_add_cancel] at hint
    obtain ⟨ρ1, hρ1, hint1⟩ := local_int Xa Fl hT1 (fun x => f x - g x) (Fl.xs_mem j) hρ hint
    obtain ⟨x1, ho1, b1, hb1, e1⟩ := ortho_holds r X _ (Fl.xs_mem j)
    rw [e1] at hint1
    obtain ⟨ρ2, hρ2, hsub, hint2⟩ := GlobalTheory.ChartChange.chart_change r X x1 b1 ho1 hb1 φ hφm hφB ρ1 hρ1 hint1
    refine ⟨_, GlobalTheory.SatOpen.isOpen_saturation r X x1 ho1 _ Metric.isOpen_ball hsub,
      ⟨0, Metric.mem_ball_self hρ2, 1, X.Γ.one_mem, b1, hb1, ?_⟩, ?_, ?_⟩
    · rw [FundSetPf.lact_one, IW.cpt_zero]; exact e1
    · rintro _ ⟨y, hy, γ, hγ, b, hb, rfl⟩ γ' hγ' b' hb'
      refine ⟨y, hy, γ' * γ, X.Γ.mul_mem hγ' hγ, rmul b b', ExtFPf.mul_mem X hb hb', ?_⟩
      rw [FundSetPf.lact_mul, ← ExtFPf.rmul_assoc, FundSetPf.lact_rmul γ (rmul _ b)]
    · exact (GlobalTheory.Unfold.lintegral_fundSet_inter_le hM r X x0 x1 ho ho1 FF hF φ hφm hφi _
        measurableSet_ball hsub).trans_lt hint2
  choose U hUo hUx hUs hUi using hloc
  obtain ⟨K, hK⟩ := Fl.family_le_coords (⋃ j, U j) (isOpen_iUnion hUo) (fun j => Set.mem_iUnion.2 ⟨j, hUx j⟩)
    (fun x hx γ hγ b hb => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨j, hUs j x hj γ hγ b hb⟩)
  have hmeas : MeasurableSet (FF \ cpt X x0 ⁻¹' ⋃ j, U j) :=
    hF.1.diff ((isOpen_iUnion hUo).preimage (FundSetPf.cont_cpt X x0)).measurableSet
  have hoff : ∫⁻ z in FF \ cpt X x0 ⁻¹' ⋃ j, U j, φ (cpt X x0 z) ∂muF X x0 < ⊤ := by
    set A : ℝ := 2 * |K| ^ ((Xa.T : ℝ) - 1 / 2) with hA
    have hA0 : 0 ≤ A := by positivity
    calc ∫⁻ z in FF \ cpt X x0 ⁻¹' ⋃ j, U j, φ (cpt X x0 z) ∂muF X x0
        ≤ ∫⁻ z in FF \ cpt X x0 ⁻¹' ⋃ j, U j, (ENNReal.ofReal A *
          ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 *
            (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) +
          ENNReal.ofReal (A * C)) ∂muF X x0 := by
          refine setLIntegral_mono' hmeas fun z hz => ?_
          have hx : cpt X x0 z ∈ X.dom := hF.2.1 hz.1
          rw [hφ, phi_of_mem Xa Fl _ _ hx, ← ENNReal.ofReal_mul hA0]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
          rw [pnorm_sq_eq_exp hx (Xa.Fp + Xa.T • Xa.L) (fun x => f x - g x)]
          exact real_bound hT1 (Real.exp_pos _).le (pnorm_sq_eq_exp hx _ f) (pnorm_sq_eq_exp hx _ g)
            (sum_pnorm_pos hx (Xa.w_nz _ hx)) (by positivity) (hK _ hx hz.2) (hC _ hx)
      _ ≤ _ := lintegral_mono_set Set.diff_subset
      _ < ⊤ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (muF_lt_top hM hfin ho hF)⟩
  have hcov : FF ⊆ (⋃ j, FF ∩ cpt X x0 ⁻¹' U j) ∪ (FF \ cpt X x0 ⁻¹' ⋃ j, U j) := by
    intro z hz
    by_cases h : cpt X x0 z ∈ ⋃ j, U j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact Or.inl (Set.mem_iUnion.2 ⟨j, hz, hj⟩)
    · exact Or.inr ⟨hz, h⟩
  have hall : ∫⁻ z in FF, φ (cpt X x0 z) ∂muF X x0 < ⊤ := by
    refine ((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans_lt
      (ENNReal.add_lt_top.2 ⟨(lintegral_iUnion_le _ _).trans_lt ?_, hoff⟩)
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun j _ => hUi j
  have hcongr : (fun z => ENNReal.ofReal (‖f (cpt X x0 z) - g (cpt X x0 z)‖ ^ 2) *
      Wdiv X Xa Fl Xa.T (cpt X x0 z)) =ᵐ[(muF X x0).restrict FF] fun z => φ (cpt X x0 z) := by
    filter_upwards [ae_restrict_mem hF.1, ae_restrict_of_ae (s := FF) (ae_exists_ne Xa Fl ho)] with z hz hs
    exact (phi_eq Xa Fl Xa.T (fun x => f x - g x) (hF.2.1 hz) (hs (hF.2.1 hz))).symm
  exact (lintegral_congr_ae hcongr).trans_lt hall
end GlobalTheory.Up.DivInFFPf

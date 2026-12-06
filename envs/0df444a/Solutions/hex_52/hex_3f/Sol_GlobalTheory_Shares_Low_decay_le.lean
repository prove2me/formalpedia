-- Prove2me | solution 1 for GlobalTheory.Shares.Low.decay_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:24.189951+00:00
-- url     : https://prove2.me/submissions/d3f51fa3-b62f-4ed2-8d23-1f889de47238

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_ba.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_eq
import Theorems.hex_51.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_phla_add_nsmul
import Theorems.hex_5b.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_nonneg
import Theorems.hex_10.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_sq
import Theorems.hex_44.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sum_pnorm_sq
import Theorems.hex_55.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_pnorm_sq
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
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
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (Xa : ArchInM X)
namespace GlobalTheory.Shares.Low
theorem _root_.solution : ∃ C : ℝ, ∀ x ∈ X.dom, ‖Xa.et x * Xa.th1 x ^ (Xa.i * (Xa.g0 / 2))‖ ^ 2 ≤
    C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) * (‖fun j => Xa.w j x‖ ^ (2 * (Xa.i * (Xa.g0 / 2)))) ^ 2 := by
  obtain ⟨K3, h3⟩ := Xa.p3
  obtain ⟨K4, h4⟩ := Xa.p4
  obtain ⟨B, hB⟩ := Xa.firstTheta_vanishes.1.1.2
  set n1 := Xa.i * (Xa.g0 / 2) with hn1
  refine ⟨|K4| * (B ^ 2) ^ n1 * |K3| ^ (2 * n1 + 1) * (Xa.N : ℝ) ^ (2 * n1), fun x hx => ?_⟩
  set W := ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 with hW
  set ρ := ‖fun j => Xa.w j x‖ with hρ
  set e := Real.exp (-phla X Xa.L x) with he
  have he0 : 0 < e := Real.exp_pos _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWle : W ≤ Xa.N * ρ ^ 2 * e := by
    rw [hW, OW.sum_pnorm_sq X _ _ hx]
    refine mul_le_mul_of_nonneg_right ?_ he0.le
    calc ∑ k, Complex.normSq (Xa.w k x) ≤ ∑ _k : Fin Xa.N, ρ ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [← Complex.sq_norm]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun j => Xa.w j x) k) 2
      _ = Xa.N * ρ ^ 2 := by simp
  have hph : phla X (n1 • Xa.de) x + n1 * phla X (2 • Xa.L - Xa.de) x = ((2 * n1 : ℕ) : ℝ) * phla X Xa.L x := by
    have h0 : phla X 0 x = 0 := by rw [IW.phla_eq X hx]; simp
    rw [← OW.phla_add_nsmul X hx]
    have : n1 • Xa.de + n1 • (2 • Xa.L - Xa.de) = 0 + (2 * n1) • Xa.L := by
      rw [smul_sub, ← mul_smul, mul_comm]; abel
    rw [this, OW.phla_add_nsmul X hx, h0, zero_add]
  have hid : ‖Xa.et x * Xa.th1 x ^ n1‖ ^ 2 * e ^ (2 * n1) =
      X.pnorm (n1 • Xa.de) Xa.et x ^ 2 * (X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2) ^ n1 := by
    rw [OW.pnorm_sq X _ _ hx, OW.pnorm_sq X _ _ hx, he, ← Real.exp_nat_mul, mul_neg, ← hph, neg_add, Real.exp_add,
      ← mul_neg, Real.exp_nat_mul, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul, norm_pow]
    ring
  have hpt : X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (BoundedSectionAlgebra.pnorm_nonneg X _ _ _) (hB x hx) 2
  have hk : ((2 * n1 : ℕ) : ℝ) = Xa.i * Xa.g0 := by
    obtain ⟨m, hm⟩ := Xa.genus_even
    have : 2 * n1 = Xa.i * Xa.g0 := by
      rw [hn1, hm, ← two_mul, Nat.mul_div_cancel_left _ two_pos]; ring
    rw [this]; push_cast; rfl
  have hexp : Real.exp (-(2 * Xa.i * Xa.ph x)) ≤ Real.exp (-(2 * Xa.c * Xa.ph x)) ^ (2 * n1 + 1) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add, hk]
    have hT : (2 : ℝ) ≤ Xa.T := by
      have h1 := Xa.T_ge
      have h2 := Xa.n_ge
      have : 2 ≤ Xa.T := by nlinarith
      exact_mod_cast this
    have hi : (1 : ℝ) ≤ Xa.i := by exact_mod_cast Xa.i_pos
    have hg : (1 : ℝ) ≤ Xa.g0 := by exact_mod_cast Xa.genus_pos
    have hc := Xa.c_pos
    have hT' := Xa.Tcg0
    have hφ := Xa.ph_nonneg x hx
    have a1 : Xa.c * Xa.g0 ≤ 1 / 2 := by nlinarith [mul_pos hc (lt_of_lt_of_le one_pos hg)]
    have a2 : Xa.c ≤ 1 / 2 := by nlinarith
    have a3 : (Xa.i * Xa.g0 + 1) * Xa.c ≤ Xa.i := by nlinarith
    have := mul_le_mul_of_nonneg_right a3 hφ
    push_cast
    nlinarith
  have hg : Real.exp (-(2 * Xa.c * Xa.ph x)) ≤ |K3| * W :=
    (h3 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hW0)
  have hpe : X.pnorm (n1 • Xa.de) Xa.et x ^ 2 ≤ |K4| * (|K3| * W) ^ (2 * n1 + 1) :=
    (h4 x hx).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (hexp.trans (pow_le_pow_left₀ (Real.exp_pos _).le hg _)) (abs_nonneg _)))
  refine le_of_mul_le_mul_right ?_ (pow_pos he0 (2 * n1))
  rw [hid]
  calc _ ≤ (|K4| * (|K3| * W) ^ (2 * n1 + 1)) * (B ^ 2) ^ n1 :=
        mul_le_mul hpe (pow_le_pow_left₀ (sq_nonneg _) hpt _) (by positivity) (by positivity)
    _ = |K4| * (B ^ 2) ^ n1 * |K3| ^ (2 * n1 + 1) * W * W ^ (2 * n1) := by ring
    _ ≤ |K4| * (B ^ 2) ^ n1 * |K3| ^ (2 * n1 + 1) * W * (Xa.N * ρ ^ 2 * e) ^ (2 * n1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hWle _) (by positivity)
    _ = _ := by ring
end GlobalTheory.Shares.Low

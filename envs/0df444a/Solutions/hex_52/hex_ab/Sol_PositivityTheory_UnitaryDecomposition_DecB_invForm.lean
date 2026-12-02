-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.DecB.invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:32.754502+00:00
-- url     : https://prove2.me/submissions/b814ace9-6b90-4f2e-bae8-431edef7781b

import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_c0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransport
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Theorems.hex_34.hex_8b.Thm_PositivityTheory_UnitaryDecomposition_DecB_Jm_sq
import Theorems.hex_0a.hex_69.Thm_PositivityTheory_UnitaryDecomposition_DecB_formT_mat
import Theorems.hex_df.hex_12.Thm_PositivityTheory_UnitaryDecomposition_DecB_formT_le
import Theorems.hex_3c.hex_d8.Thm_PositivityTheory_UnitaryDecomposition_DecB_sum_comp
import Theorems.hex_6e.hex_5f.Thm_P2M_PositivityTheory_UnitaryDecomposition_DecB_cay_mem__f7b927b0657e
import Theorems.hex_a2.hex_7f.Thm_PositivityTheory_UnitaryDecomposition_DecB_act_coe
import Theorems.hex_b8.hex_af.Thm_PositivityTheory_UnitaryDecomposition_DecB_act_one_coe
import Theorems.hex_ad.hex_fa.Thm_PositivityTheory_UnitaryDecomposition_DecB_extendHalfPlane_coe_point
import Theorems.hex_4b.hex_92.Thm_PositivityTheory_UnitaryDecomposition_DecB_one_ext
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_7f.hex_7d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_sum
import Theorems.hex_a7.hex_b7.Thm_CompanionTheory_D_gk_FinalFormK_act_coe
import Theorems.hex_8a.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_act_one_coe
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f4.hex_b1.Thm_GlobalTheory_CompanionTheory_ZuckToRaw_act_coe
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_T_CasimirDiagonalSum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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


section
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
namespace PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
section Lin
variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Lin
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
private theorem formT_add_right {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin m → Bool) (y x x' : Fin m → H) : formT ε y (x + x') = formT ε y x + formT ε y x' := by
  unfold formT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.add_apply, inner_add_right, mul_add]
private theorem formT_add_left {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin m → Bool) (y y' x : Fin m → H) : formT ε (y + y') x = formT ε y x + formT ε y' x := by
  unfold formT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.add_apply, inner_add_left, mul_add]
private theorem formT_smul_right {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin m → Bool) (a : ℂ) (y x : Fin m → H) : formT ε y (a • x) = a * formT ε y x := by
  unfold formT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, inner_smul_right]
  ring
private theorem formT_smul_left {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin m → Bool) (a : ℂ) (y x : Fin m → H) : formT ε (a • y) x = star a * formT ε y x := by
  unfold formT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, inner_smul_left, Complex.star_def]
  ring
private theorem ext1_add' (T : URep k r) {x x' : T.R.H} (hx : x ∈ T.R.sm) (hx' : x' ∈ T.R.sm) :
    ext1 T (x + x') = ext1 T x + ext1 T x' := by
  have h : x + x' ∈ T.R.sm := T.R.smSub.add_mem hx hx'
  apply one_ext
  rw [extendHalfPlane_coe_point T h, Pi.add_apply, Submodule.coe_add, extendHalfPlane_coe_point T hx, extendHalfPlane_coe_point T hx']
private theorem ext1_smul (T : URep k r) (a : ℂ) {x : T.R.H} (hx : x ∈ T.R.sm) :
    ext1 T (a • x) = a • ext1 T x := by
  have h : a • x ∈ T.R.sm := T.R.smSub.smul_mem a hx
  apply one_ext
  rw [extendHalfPlane_coe_point T h, Pi.smul_apply, Submodule.coe_smul, extendHalfPlane_coe_point T hx]
private theorem sn_one_ext1_eq_norm_dsigW (T : URep k r) {x : T.R.H} (hx : x ∈ T.R.sm) (W : List (Mx k r)) :
    CompanionTheory.Zuck.sn (one T) W (ext1 T x) = ‖PI.UpqRep.dsigW T.R.σ W x‖ := by
  show ∑ c : Unit, ‖PI.UpqRep.dsigW T.R.σ W (ext1 T x c : T.R.H)‖ = _
  rw [Fintype.sum_unique]
  show ‖PI.UpqRep.dsigW T.R.σ W (ext1 T x () : T.R.H)‖ = _
  rw [extendHalfPlane_coe_point T hx]
private theorem sn_nil_eq_sum_norm (U : URep k r) (w : M (vr k r true, U)) :
    CompanionTheory.Zuck.sn (vr k r true, U) [] w = ∑ c, ‖(w c : U.R.H)‖ := rfl
end PositivityTheory.UnitaryDecomposition.DecB
end
end

set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace PositivityTheory.UnitaryDecomposition.DecB
theorem _root_.solution {U T T' : URep k r} {P : Mx k r} (hP : IsCayleyU k r ε P) (i : M (one T) →ₗ[ℂ] M (vr k r true, U))
    (i' : M (one T') →ₗ[ℂ] M (vr k r true, U)) (hi : IsHom (one T) (vr k r true, U) i)
    (hi' : IsHom (one T') (vr k r true, U) i') :
    IsInvForm T.R T'.R fun x y => formT ε (dn U P (i' (ext1 T' y))) (dn U P (i (ext1 T x))) := by
  have hJ : (Jm ε)⁻¹ = Jm ε := Matrix.inv_eq_left_inv (Jm_sq ε)
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1.1
  unfold BranchingSupport.IsInvForm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx x' hx' y hy
    simp only [ext1_add' T hx hx', map_add, formT_add_right]
  · intro a x hx y hy
    simp only [ext1_smul T a hx, map_smul, formT_smul_right]
  · intro x hx y hy y' hy'
    simp only [ext1_add' T' hy hy', map_add, formT_add_left]
  · intro a x hx y hy
    simp only [ext1_smul T' a hy, map_smul, formT_smul_left]
  · intro g hg x hx y hy
    have e1 : ∀ (T0 : URep k r) {z : T0.R.H}, z ∈ T0.R.sm →
        ext1 T0 (T0.R.σ g z) = CompanionTheory.Zuck.act (one T0) g (ext1 T0 z) := by
      intro T0 z hz
      have hm : T0.R.σ g z ∈ T0.R.sm := by
        have h0 := (CompanionTheory.Zuck.act (one T0) g (ext1 T0 z) ()).2
        rw [act_one_coe T0 hg, extendHalfPlane_coe_point T0 hz] at h0
        exact h0
      apply one_ext
      rw [extendHalfPlane_coe_point T0 hm, act_one_coe T0 hg, extendHalfPlane_coe_point T0 hz]
    have eB : P⁻¹ * (P * g * P⁻¹)⁻¹ = g⁻¹ * P⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hdet, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have e2 : ∀ w : M (vr k r true, U), dn U P (CompanionTheory.Zuck.act (vr k r true, U) g w) =
        fun c => ∑ d, (P * g * P⁻¹)⁻¹ d c • U.R.σ g (dn U P w d) := by
      intro w
      funext c
      show ∑ d, P⁻¹ d c • ((CompanionTheory.Zuck.act (vr k r true, U) g w d : U.R.H)) =
        ∑ d, (P * g * P⁻¹)⁻¹ d c • U.R.σ g (∑ e, P⁻¹ e d • (w e : U.R.H))
      simp only [act_coe U hg, map_sum, map_smul]
      rw [sum_comp, sum_comp, eB]
    have hB : (P * g * P⁻¹)⁻¹ * Jm ε * ((P * g * P⁻¹)⁻¹)ᴴ = Jm ε := by
      have hC := cay_mem' hP hg
      have h2 : ((P * g * P⁻¹)ᴴ * Jm ε * (P * g * P⁻¹))⁻¹ = (Jm ε)⁻¹ := by rw [hC]
      rw [Matrix.mul_inv_rev ((P * g * P⁻¹)ᴴ * Jm ε) (P * g * P⁻¹), Matrix.mul_inv_rev ((P * g * P⁻¹)ᴴ) (Jm ε),
        hJ] at h2
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]
      exact h2
    have hiso : ∀ v w : U.R.H, ⟪U.R.σ g v, U.R.σ g w⟫_ℂ = ⟪v, w⟫_ℂ := by
      intro v w
      let L : U.R.H →ₗᵢ[ℂ] U.R.H :=
        { toLinearMap := (U.R.σ g : U.R.H →ₗ[ℂ] U.R.H), norm_map' := U.rep.2.1 g hg }
      exact L.inner_map_map v w
    have hi1 := LinearMap.congr_fun (hi.equiv g hg) (ext1 T x)
    have hi2 := LinearMap.congr_fun (hi'.equiv g hg) (ext1 T' y)
    simp only [LinearMap.comp_apply] at hi1 hi2
    simp only []
    rw [e1 T hx, e1 T' hy, hi1, hi2, e2, e2, formT_mat ε _ hB]
    unfold formT
    simp only [hiso]
  · obtain ⟨C1, Ws, hWs, hb1⟩ := hi.cont [] (by intro Y hY; simp at hY)
    obtain ⟨C2, Ws', hWs', hb2⟩ := hi'.cont [] (by intro Y hY; simp at hY)
    refine ⟨(∑ c, (∑ d, ‖P⁻¹ d c‖) ^ 2) * C1 * C2, Ws, Ws', ?_, ?_⟩
    · intro W hW X hX
      rcases List.mem_append.mp hW with h | h
      · exact hWs W h X hX
      · exact hWs' W h X hX
    · intro x hx y hy
      have s1 := hb1 (ext1 T x)
      have s2 := hb2 (ext1 T' y)
      simp only [sn_one_ext1_eq_norm_dsigW T hx, sn_one_ext1_eq_norm_dsigW T' hy, sn_nil_eq_sum_norm] at s1 s2
      have hK : 0 ≤ ∑ c, (∑ d, ‖P⁻¹ d c‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have n1 : 0 ≤ ∑ d, ‖(i (ext1 T x) d : U.R.H)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have n2 : 0 ≤ ∑ d, ‖(i' (ext1 T' y) d : U.R.H)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ‖formT ε (dn U P (i' (ext1 T' y))) (dn U P (i (ext1 T x)))‖
          ≤ (∑ c, (∑ d, ‖P⁻¹ d c‖) ^ 2) *
              ((∑ d, ‖(i (ext1 T x) d : U.R.H)‖) * ∑ d, ‖(i' (ext1 T' y) d : U.R.H)‖) :=
            formT_le ε P⁻¹ (fun d => (i' (ext1 T' y) d : U.R.H)) (fun d => (i (ext1 T x) d : U.R.H))
        _ ≤ (∑ c, (∑ d, ‖P⁻¹ d c‖) ^ 2) *
              ((C1 * (List.map (fun W => ‖PI.UpqRep.dsigW T.R.σ W x‖) Ws).sum) *
                (C2 * (List.map (fun W => ‖PI.UpqRep.dsigW T'.R.σ W y‖) Ws').sum)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul s1 s2 n2 (n1.trans s1)) hK
        _ = (∑ c, (∑ d, ‖P⁻¹ d c‖) ^ 2) * C1 * C2 * (List.map (fun W => ‖PI.UpqRep.dsigW T.R.σ W x‖) Ws).sum *
              (List.map (fun W => ‖PI.UpqRep.dsigW T'.R.σ W y‖) Ws').sum := by ring
end PositivityTheory.UnitaryDecomposition.DecB

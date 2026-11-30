-- Prove2me | solution 1 for GlobalTheory.RowVal.all_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:03.928829+00:00
-- url     : https://prove2.me/submissions/5900bd26-824c-4295-a0fe-0d2a7ac1adcd

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfActionLinearPartStatement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_55.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsOrthogonalAdjointProjectorsPlacePairsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairDataStatement
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SubstOneVariableUncurryEqSubst
import Theorems.hex_72.hex_91.Thm_GlobalTheory_RowVal_subst_oneVariableUncurry_eq_subst
import Theorems.hex_49.hex_08.Thm_P2M_GlobalTheory_RowVal_subst_prod__24120c69bb05
import Theorems.hex_7c.hex_f2.Thm_GlobalTheory_RowVal_subst_subst
import Theorems.hex_88.hex_30.Thm_GlobalTheory_RowVal_cc_genVec
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_RowVal_cc_hL
import Theorems.hex_b9.hex_a5.Thm_GlobalTheory_RowVal_cc_ex
import Theorems.hex_6d.hex_22.Thm_GlobalTheory_RowVal_cc_hRow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_MinorShiftJet_subst_mvExp
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_PlaceProj_IsLim_ev
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_RowVal_cc_subst
import Theorems.hex_56.hex_91.Thm_GlobalTheory_RowVal_mvExp_sum
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_RowVal_subst_mvExp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
noncomputable section
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal
open MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)] (p : ∀ o, PairData Y d (I o))
namespace GlobalTheory.RowVal
theorem _root_.solution (n : ℕ) (gr : ∀ o, Fin n → MvPowerSeries (WV (I o)) C) (f : Fin n → MvPowerSeries (Fin dd) C)
    (hf : ∀ ρ (v : WVO I → Fin n × WVO I),
      subst (fun i => subst (genVec Y p v) (un1 (Y.ex i))) (f ρ * mvExp ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0))) =
        ∏ o, subst (fun x : WV (I o) => (X (v ⟨o, x⟩) : MvPowerSeries (Fin n × WVO I) C))
          (gr o ρ * mvExp (Y.raw (p o)).hRow)) :
    subst (fun s : Fin n × Fin dd => subst (genVec Y p fun w : WVO I => (s.1, w)) (un1 (Y.ex s.2)))
      ((∏ ρ, subst (fun i : Fin dd => (X (ρ, i) : PS C n dd)) (f ρ)) *
        FB.expS C ((Y.k : C) • ∑ b : Fin n, ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0))) =
      ∏ o, subst (fun x : Fin n × WV (I o) => (X (x.1, (⟨o, x.2⟩ : WVO I)) : MvPowerSeries (Fin n × WVO I) C))
        (∏ ρ, (rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.raw (p o)).hRow))) := by
  have cL : constantCoeff ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0)) = 0 := by
    rw [constantCoeff_smul, constantCoeff_uncurry, cc_hL, smul_zero]
  have cX : ∀ (ρ : Fin n) (i : Fin dd), constantCoeff (X (ρ, i) : PS C n dd) = 0 := fun _ _ => constantCoeff_X _
  have hE : ∀ s : Fin n × Fin dd,
      constantCoeff (subst (genVec Y p fun w : WVO I => (s.1, w)) (un1 (Y.ex s.2))) = 0 :=
    fun s => by rw [cc_subst (cc_genVec Y p _), cc_ex]
  have e1 : (Y.k : C) • ∑ b : Fin n, ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0) =
      ∑ b : Fin n, subst (fun i : Fin dd => (X (b, i) : PS C n dd)) ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [subst_smul (hasSubst_of_constantCoeff_zero (cX b)), subst_oneVariableUncurry_eq_subst _ (cX b)]
    unfold ev
    congr 2
    funext ⟨g, x⟩
    fin_cases g
    rfl
  have c2 : ∀ b : Fin n, constantCoeff (subst (fun i : Fin dd => (X (b, i) : PS C n dd))
      ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0))) = 0 := fun b => by rw [cc_subst (cX b), cL]
  rw [e1, FB.expS, ← mvExp_eq_subst (by rw [map_sum]; exact Finset.sum_eq_zero fun b _ => c2 b), mvExp_sum _ c2,
    ← Finset.prod_mul_distrib, subst_prod' hE]
  have cU : ∀ o (x : Fin n × WV (I o)),
      constantCoeff (X (x.1, (⟨o, x.2⟩ : WVO I)) : MvPowerSeries (Fin n × WVO I) C) = 0 :=
    fun _ _ => constantCoeff_X _
  have e2 : ∀ o, subst (fun x : Fin n × WV (I o) => (X (x.1, (⟨o, x.2⟩ : WVO I)) : MvPowerSeries (Fin n × WVO I) C))
        (∏ ρ, (rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.raw (p o)).hRow))) =
      ∏ ρ, subst (fun x : WV (I o) => (X (ρ, (⟨o, x⟩ : WVO I)) : MvPowerSeries (Fin n × WVO I) C))
          (gr o ρ * mvExp (Y.raw (p o)).hRow) := by
    intro o
    rw [subst_prod' (cU o)]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    have cR : ∀ w : WV (I o), constantCoeff (X (ρ, w) : MvPowerSeries (Fin n × WV (I o)) C) = 0 :=
      fun _ => constantCoeff_X _
    unfold rowCopy
    rw [← subst_mvExp cR (cc_hRow Y p o), ← subst_mul (hasSubst_of_constantCoeff_zero cR), subst_subst cR (cU o)]
    congr 1
    funext w
    rw [subst_X (hasSubst_of_constantCoeff_zero (cU o))]
  simp only [e2]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [← subst_mvExp (cX ρ) cL, ← subst_mul (hasSubst_of_constantCoeff_zero (cX ρ)), subst_subst (cX ρ) hE,
    ← hf ρ fun w => (ρ, w)]
  congr 1
  funext i
  rw [subst_X (hasSubst_of_constantCoeff_zero hE)]
end GlobalTheory.RowVal

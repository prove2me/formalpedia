-- Prove2me | solution 1 for GlobalTheory.ValSelf.exists_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:42:19.151487+00:00
-- url     : https://prove2.me/submissions/3a71c046-7cae-4be8-b4ad-693d352d32b8

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_ae.hex_b5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAdm
import Definitions.hex_a5.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCMain
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Definitions.hex_75.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAdjointIntegralEndOfLadicLimit
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_73.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLadicSeparatingSequenceEmbeddingsStatement
import Definitions.hex_62.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DiagonalSplitStatement
import Definitions.hex_72.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralSeriesFrameEqProdRowsStatement
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEndomorphismPairW0Statement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlaceStatement
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValEqSelf
import Theorems.hex_0e.hex_c7.Thm_GlobalTheory_ValSelf_exists_sep
import Theorems.hex_33.hex_bb.Thm_GlobalTheory_ValSelf_mul_eq_zero_of_range
import Theorems.hex_ea.hex_10.Thm_GlobalTheory_ValSelf_mul_eq_self_of_range
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_1d.hex_0d.Thm_GlobalTheory_T_exists_endomorphism_pair_w0
import Theorems.hex_65.hex_5b.Thm_GlobalTheory_T_exists_integralSeries_frame_eq_prod_rows
import Theorems.hex_2f.hex_68.Thm_GlobalTheory_T_gauge_biadditive_symm_adjoint_integralEnd
import Theorems.hex_a6.hex_dc.Thm_GlobalTheory_T_hasGaugeAdjointLieProjectors_selfConjugatePlace
import Theorems.hex_26.hex_2f.Thm_GlobalTheory_T_isIntegralGaugedFormalGroupLaw_selfConjugateSquare
import Theorems.hex_6f.hex_7c.Thm_GlobalTheory_T_sum_hEnd_sub_hEnd_mem_logInt
import Theorems.hex_8e.hex_33.Thm_P2M_Formalism_L2_FormalSeriesBounds_fin_two_eq_one_sub_of_ne__93512bbd28f7
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_apply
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
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ValSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {Orb : Type} {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
namespace GlobalTheory.ValSelf
theorem _root_.solution [Fintype Orb] (p : ∀ o, SelfData Y d (I0 o)) (hs : SelfSep Y p) (o₀ : Orb)
    (gr : ∀ o, MvPowerSeries (WV fun _ => I0 o) C) (hg : ∀ o, gr o ∈ ExpInt (Y.rawSelf (p o)) V) :
    ∃ F : MvPowerSeries (Fin 2 × Fin dd) C, IntS V F ∧
      MvPowerSeries.subst (fun x : Fin 2 × Fin dd => MvPowerSeries.subst
        (fun i : Fin 2 × Fin dd => ∑ w : WVO fun o (_ : Fin 2) => I0 o, (Y.rawSelf (p w.1)).u w.2.1 w.2.2 i •
          (MvPowerSeries.X w : MvPowerSeries (WVO fun o (_ : Fin 2) => I0 o) C)) (inCol x.1 (un1 (Y.ex x.2))))
        (F * mvExp ((Y.k : C) • ∑ col : Fin 2, inCol col (un1 (Y.B.hL C Y.h Y.w0)))) =
      ∏ o, MvPowerSeries.subst (fun w : WV fun _ => I0 o =>
        (MvPowerSeries.X (⟨o, w⟩ : WVO fun o (_ : Fin 2) => I0 o) : MvPowerSeries (WVO fun o (_ : Fin 2) => I0 o) C))
        (gr o * mvExp (Y.rawSelf (p o)).hRow) := by
  classical
  have hL := GlobalTheory.T.isIntegralGaugedFormalGroupLaw_selfConjugateSquare C V O dd Y d _ (p o₀)
  obtain ⟨W, W', hW, hWW, hWv, hWh⟩ := GlobalTheory.T.exists_endomorphism_pair_w0 C V O dd Y d _ (p o₀)
  choose P hP01 hP10 hPid hPk hPr using fun o => GlobalTheory.T.hasGaugeAdjointLieProjectors_selfConjugatePlace C V O dd Y d _ (p o)
  choose E E' hE hEid hEk using exists_sep Y p hs
  obtain ⟨-, -, cmul, czero, -, -, cadj⟩ := GlobalTheory.T.gauge_biadditive_symm_adjoint_integralEnd C V d _ _ (Y.rawSelf (p o₀)) hL
  have hPg : ∀ o g, IsEnd (Y.rawSelf (p o₀)) V (P o g) (P o (1 - g)) := by
    intro o g
    fin_cases g
    · exact hP01 o
    · exact hP10 o
  have hE0 : ∀ o, IsEnd (Y.rawSelf (p o₀)) V (E o) (E' o) := hE
  have hπ : ∀ o g, IntEnd (Y.rawSelf (p o₀)) V (P o g * E o) := fun o g => cmul _ _ (hPg o g).1 (hE0 o).1
  have hr : ∀ o g v, ∃ b : I0 o → C, (P o g * E o).mulVec v = ∑ c, b c • (Y.rawSelf (p o)).u g c := fun o g v => by
    rw [← Matrix.mulVec_mulVec]; exact hPr o g _
  have hWu : ∀ o g c, W.mulVec ((Y.rawSelf (p o)).u g c) =
      (p o).em ((p o).ty0 c) Y.w0 • (Y.rawSelf (p o)).u g c := by
    intro o g c
    funext x
    rw [hWv]
    have h1 := congrFun ((p o).e_eig c Y.w0) x.2
    simp only [linAct, FBChart.rawSelf, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [mul_left_comm, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcore := GlobalTheory.T.sum_hEnd_sub_hEnd_mem_logInt C V d _ _ (Y.rawSelf (p o₀)) hL Orb (fun o g => P o g * E o) W W' hπ hW hWW (by
    intro o g o' g' hne
    have hWπ := cmul _ _ hW.1 (hπ o' g')
    by_cases ho : o' = o
    · subst ho
      have hgg : g' = g := by
        by_contra h
        exact hne ⟨rfl, fin_two_eq_one_sub_of_ne' _ _ h⟩
      subst hgg
      have h1 := cadj _ _ _ _ (hPg o' g') (hπ o' g') hWπ
      rw [mul_eq_self_of_range (hr o' g') (hPid o' g'), ← Matrix.mul_assoc (P o' (1 - g')) W,
        mul_eq_zero_of_range (A := P o' (1 - g') * W) (hr o' g'), (czero _).1, sub_zero] at h1
      · exact h1
      · intro c
        have h2 := hPk o' (1 - g') c
        rw [sub_sub_cancel] at h2
        rw [← Matrix.mulVec_mulVec, hWu, Matrix.mulVec_smul, h2, smul_zero]
    · have h1 := cadj _ _ _ _ (hE0 o) (hπ o g) hWπ
      rw [mul_eq_self_of_range (hr o g) (hEid o g), ← Matrix.mul_assoc (E' o) W,
        mul_eq_zero_of_range (A := E' o * W) (hr o' g'), (czero _).1, sub_zero] at h1
      · exact h1
      · intro c
        rw [← Matrix.mulVec_mulVec, hWu, Matrix.mulVec_smul, (hEk o o' ho g' c).2, smul_zero])
  rw [hWh]
  refine GlobalTheory.T.exists_integralSeries_frame_eq_prod_rows C V d Orb _ _ (fun o => Y.rawSelf (p o)) d _ (Y.rawSelf (p o₀)) hL (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun o g => P o g * E o) W hπ ?_ ?_ hcore gr hg
  · intro o g c
    rw [← Matrix.mulVec_mulVec, hEid, hPid]
  · intro o g o' g' c hne
    rw [← Matrix.mulVec_mulVec]
    by_cases ho : o' = o
    · subst ho
      have hgg : g' = 1 - g := fin_two_eq_one_sub_of_ne' _ _ fun h => hne (by rw [h])
      subst hgg
      rw [hEid, hPk]
    · rw [(hEk o o' ho g' c).1, Matrix.mulVec_zero]
end GlobalTheory.ValSelf

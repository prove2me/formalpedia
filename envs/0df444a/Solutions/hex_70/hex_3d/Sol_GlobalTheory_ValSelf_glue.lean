-- Prove2me | solution 1 for GlobalTheory.ValSelf.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:26.039226+00:00
-- url     : https://prove2.me/submissions/fc58c3bf-4d88-4cef-bd59-40d82c0715b2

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
import Theorems.hex_17.hex_73.Thm_GlobalTheory_ValSelf_cc_linCol
import Theorems.hex_b2.hex_c1.Thm_GlobalTheory_ValSelf_linCol_pl
import Theorems.hex_47.hex_e9.Thm_GlobalTheory_ValSelf_linCol_out
import Theorems.hex_0c.hex_13.Thm_GlobalTheory_ValSelf_subst_zero_of_cc
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst
import Theorems.hex_86.hex_cc.Thm_GlobalTheory_ActionLimit_subst_singlePointUncurry
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_MinorShiftJet_subst_mvExp
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_RowLawSquare_subst_singlePointUncurry
import Theorems.hex_56.hex_91.Thm_GlobalTheory_RowVal_mvExp_sum
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_RowVal_subst_mvExp
import Theorems.hex_92.hex_20.Thm_GlobalTheory_teichSelf_subst_inCol
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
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
open MvPowerSeries
variable {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) {ω : Type} [Fintype ω] (u : ω → Fin 2 × Fin dd → C)
namespace GlobalTheory.ValSelf
theorem _root_.solution (ex : Pt C 1 dd) (hex : ∀ i, constantCoeff (ex i) = 0) (hl : PS C 1 dd) (hhl : constantCoeff hl = 0)
    (k : C) (F : Fin N → MvPowerSeries (Fin 2 × Fin dd) C) :
    subst (fun s : Fin n × Fin dd => subst (fun j : Fin dd => linCol pl u (s.1, j)) (un1 (ex s.2)))
      ((∏ ρ, subst (fun x : Fin 2 × Fin dd => (X (pl (ρ, x.1), x.2) : PS C n dd)) (F ρ)) *
        FB.expS C (k • ∑ b : Fin n, ev (n := n) ![pt C dd b] hl)) =
    ∏ ρ, subst (fun w : ω => (X (ρ, w) : MvPowerSeries (Fin N × ω) C))
      (subst (fun x : Fin 2 × Fin dd => subst (fun i : Fin 2 × Fin dd => ∑ w, u w i • (X w : MvPowerSeries ω C))
        (inCol x.1 (un1 (ex x.2)))) (F ρ * mvExp (k • ∑ col : Fin 2, inCol col (un1 hl)))) := by
  classical
  set E : Fin n × Fin dd → MvPowerSeries (Fin N × ω) C :=
    fun s => subst (fun j : Fin dd => linCol pl u (s.1, j)) (un1 (ex s.2)) with hE
  set e : Fin 2 × Fin dd → MvPowerSeries ω C := fun x =>
    subst (fun i : Fin 2 × Fin dd => ∑ w, u w i • (X w : MvPowerSeries ω C)) (inCol x.1 (un1 (ex x.2))) with he
  have hex' : ∀ i, constantCoeff (un1 (ex i)) = 0 := fun i => by rw [constantCoeff_uncurry, hex]
  have hl' : constantCoeff (un1 hl) = 0 := by rw [constantCoeff_uncurry, hhl]
  have hL0 : ∀ i : Fin 2 × Fin dd, constantCoeff (∑ w, u w i • (X w : MvPowerSeries ω C)) = 0 := fun i => by simp
  have he1 : ∀ x, e x = subst (fun j => ∑ w, u w (x.1, j) • (X w : MvPowerSeries ω C)) (un1 (ex x.2)) := fun x =>
    teichSelf_subst_inCol _ hL0 _ _
  have he0 : ∀ x, constantCoeff (e x) = 0 := fun x => by
    rw [he1]; exact constantCoeff_subst_zero (fun j => hL0 _) (hex' _)
  have hE0 : ∀ s, constantCoeff (E s) = 0 := fun s =>
    constantCoeff_subst_zero (fun j => cc_linCol pl u _) (hex' _)
  have hES := hasSubst_of_constantCoeff_zero hE0
  have heS := hasSubst_of_constantCoeff_zero he0
  have hRS : ∀ ρ : Fin N, HasSubst (fun w : ω => (X (ρ, w) : MvPowerSeries (Fin N × ω) C)) := fun ρ =>
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hE1 : ∀ ρ (x : Fin 2 × Fin dd), subst (fun w : ω => (X (ρ, w) : MvPowerSeries (Fin N × ω) C)) (e x) =
      E (pl (ρ, x.1), x.2) := by
    intro ρ x
    rw [he1, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun j => hL0 _) (hRS ρ)]
    show _ = subst (fun j : Fin dd => linCol pl u (pl (ρ, x.1), j)) (un1 (ex x.2))
    congr 1
    funext j
    rw [linCol_pl, ← coe_substAlgHom (hRS ρ), map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, coe_substAlgHom, subst_X (hRS ρ)]
  have hcb : ∀ b : Fin n, ev (n := n) ![pt C dd b] hl = subst (fun j => (X (b, j) : PS C n dd)) (un1 hl) := by
    intro b
    rw [ActionLimit.subst_singlePointUncurry _ (fun _ => constantCoeff_X _)]
    unfold ev
    congr 1
    funext q
    rw [Subsingleton.elim q.1 0]
    rfl
  have hc1 : constantCoeff (k • ∑ b : Fin n, ev (n := n) ![pt C dd b] hl) = 0 := by
    rw [constantCoeff_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro b _
    rw [hcb]
    exact constantCoeff_subst_zero (fun _ => constantCoeff_X _) hl'
  have hc2 : constantCoeff (k • ∑ col : Fin 2, inCol col (un1 hl)) = 0 := by
    rw [constantCoeff_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro b _
    exact constantCoeff_subst_zero (fun _ => constantCoeff_X _) hl'
  have hG0 : ∀ ρ (x : Fin 2 × Fin dd), constantCoeff (E (pl (ρ, x.1), x.2)) = 0 := fun ρ x => hE0 _
  have hR : ∀ ρ, subst (fun w : ω => (X (ρ, w) : MvPowerSeries (Fin N × ω) C))
      (subst e (F ρ * mvExp (k • ∑ col : Fin 2, inCol col (un1 hl)))) =
      subst (fun x : Fin 2 × Fin dd => E (pl (ρ, x.1), x.2)) (F ρ) *
        mvExp (k • ∑ col : Fin 2, subst (fun j => E (pl (ρ, col), j)) (un1 hl)) := by
    intro ρ
    have hS := hasSubst_of_constantCoeff_zero (hG0 ρ)
    rw [subst_comp_subst_apply heS (hRS ρ)]
    simp only [hE1]
    rw [subst_mul hS, subst_mvExp (hG0 ρ) hc2, ← coe_substAlgHom hS, map_smul, map_sum]
    simp only [coe_substAlgHom, teichSelf_subst_inCol _ (hG0 ρ)]
  simp only [hR]
  rw [Finset.prod_mul_distrib, subst_mul hES]
  congr 1
  · rw [← coe_substAlgHom hES, map_prod]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [coe_substAlgHom, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) hES]
    simp only [subst_X hES]
  · unfold FB.expS
    rw [← mvExp_eq_subst hc1, subst_mvExp hE0 hc1, ← mvExp_sum]
    · congr 1
      rw [← Finset.smul_sum, ← coe_substAlgHom hES, map_smul, map_sum]
      congr 1
      have h1 : ∀ b : Fin n, substAlgHom hES (ev (n := n) ![pt C dd b] hl) = subst (fun j => E (b, j)) (un1 hl) := by
        intro b
        rw [coe_substAlgHom, hcb,
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) hES]
        simp only [subst_X hES]
      simp only [h1]
      rw [← Fintype.sum_prod_type' (f := fun ρ col => subst (fun j => E (pl (ρ, col), j)) (un1 hl))]
      symm
      refine Fintype.sum_of_injective pl pl.injective _ _ ?_ fun _ => rfl
      intro b hb
      have hb' : ∀ y, pl y ≠ b := fun y h => hb ⟨y, h⟩
      have h2 : (fun j => E (b, j)) = fun _ => 0 := by
        funext j
        show subst (fun i : Fin dd => linCol pl u (b, i)) (un1 (ex j)) = 0
        simp only [linCol_out pl u b hb']
        exact subst_zero_of_cc (hex' j)
      rw [h2]
      exact subst_zero_of_cc hl'
    · intro ρ
      rw [constantCoeff_smul, map_sum, Finset.sum_eq_zero, smul_zero]
      intro b _
      exact constantCoeff_subst_zero (fun _ => hE0 _) hl'
end GlobalTheory.ValSelf

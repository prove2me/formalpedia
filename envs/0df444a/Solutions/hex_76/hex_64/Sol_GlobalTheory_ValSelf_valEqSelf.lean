-- Prove2me | solution 1 for GlobalTheory.ValSelf.valEqSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:43.775086+00:00
-- url     : https://prove2.me/submissions/95bca861-ea98-4739-b16a-eb9c607841c4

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
import Theorems.hex_74.hex_0a.Thm_GlobalTheory_ValSelf_exists_plane
import Theorems.hex_17.hex_73.Thm_GlobalTheory_ValSelf_cc_linCol
import Theorems.hex_70.hex_3d.Thm_GlobalTheory_ValSelf_glue
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_da.Thm_Formalism_L2_FormalSeriesBounds_RF_jetAt0_one
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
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
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_MinorShiftJet_subst_mvExp
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_RowLawSquare_intS_X
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_RowLawSquare_intS_subst
import Theorems.hex_ff.hex_77.Thm_GlobalTheory_RowLaw_GermRing_intS_X
import Theorems.hex_85.hex_24.Thm_GlobalTheory_RowLaw_GermRing_intS_subst
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_RowVal_cc_subst
import Theorems.hex_0f.hex_52.Thm_GlobalTheory_RowVal_intS_X
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_RowVal_intS_prod
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_RowVal_subst_mvExp
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_T_admissibleRows_value_eq_rowGauge
import Theorems.hex_8e.hex_05.Thm_GlobalTheory_T_constantCoeff_derivationPolynomial_eq_jetAt0
import Theorems.hex_1e.hex_90.Thm_GlobalTheory_T_integralGerm_eq_gaugedFormalGroupLaw_expIntegral
import Theorems.hex_20.hex_bc.Thm_GlobalTheory_T_invariantDerivations_constant_in_logCoordinates
import Theorems.hex_26.hex_2f.Thm_GlobalTheory_T_isIntegralGaugedFormalGroupLaw_selfConjugateSquare
import Theorems.hex_96.hex_6f.Thm_GlobalTheory_T_jetAt0_prod_subst_disjoint_variables
import Theorems.hex_64.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_cc_expS
import Theorems.hex_78.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_cc_hL
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (Orb : Type) [Fintype Orb] (I0 : Orb → Type) [∀ o, Fintype (I0 o)] (p : ∀ o, SelfData Y d (I0 o)) (H : ∀ o, (Y.rawSelf (p o)).Hyps V) (Ls : LetSys C dd) (n : ℕ), ValEqSelfSt Y p H Ls n := by
  intro C _ _ V O _ _ dd Y d _ Orb _ I0 _ p H Ls n hs N pl P _ Po hQ kind hk S t ht gr hg
  classical
  obtain ⟨co, hco, hQ⟩ := hQ
  have hl0 : MvPowerSeries.constantCoeff (Y.B.hL C Y.h Y.w0) = 0 :=
    ReciprocityTheory.ChartRestriction.G.TB.SCPf.cc_hL Y.B Y.h Y.gauge Y.w0
  set u : (WVO fun o (_ : Fin 2) => I0 o) → Fin 2 × Fin dd → C :=
    fun w => (Y.rawSelf (p w.1)).u w.2.1 w.2.2 with hu
  have hE0 : ∀ s : Fin n × Fin dd, MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun j : Fin dd => linCol pl u (s.1, j)) (un1 (Y.ex s.2))) = 0 := fun s =>
    constantCoeff_subst_zero (fun j => cc_linCol pl u _) (by rw [constantCoeff_uncurry, Y.ex_const])
  have hjet := GlobalTheory.T.constantCoeff_derivationPolynomial_eq_jetAt0 C dd n (Y.B.FK C) _ (Ls.cp n) (Ls.uv n) _ _ hE0 co P (by
    intro ℓ hℓ
    refine GlobalTheory.T.invariantDerivations_constant_in_logCoordinates C V O dd Y n _ (linCol pl u) (cc_linCol pl u) _ _ _ ?_
    intro b j
    obtain ⟨ρ, col, hpl, h0, h1⟩ := hco ℓ hℓ
    have h2 : ∀ x, MvPowerSeries.pderiv C x (linCol pl u (b, j)) =
        MvPowerSeries.C (∑ col : Fin 2, if pl (x.1, col) = b then u x.2 (col, j) else 0) := by
      intro x
      unfold linCol
      rw [map_sum, Finset.sum_eq_single x]
      · rw [Derivation.map_smul, MvPowerSeries.pderiv_X_self, MvPowerSeries.smul_eq_C_mul, mul_one]
      · intro y _ hy
        rw [Derivation.map_smul, MvPowerSeries.pderiv_X_of_ne hy, smul_zero]
      · simp
    have h3 : ∀ col', ∑ w, co ℓ (ρ, w) * u w (col', j) = if col' = col then Ls.uv n ℓ j else 0 := by
      intro col'
      have := congrFun h1 (col', j)
      simpa [Finset.sum_apply, hu] using this.symm
    simp only [h2, MvPowerSeries.smul_eq_C_mul, ← map_mul]
    rw [← map_sum, Fintype.sum_prod_type, Finset.sum_eq_single ρ]
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, h3, ← hpl]
      rw [Finset.sum_eq_single col]
      · by_cases hb : b = pl (ρ, col)
        · simp [hb]
        · simp [hb, Ne.symm hb]
      · intro c _ hc
        simp [hc]
      · simp
    · intro ρ' _ hρ
      simp [h0 ρ' _ hρ]
    · simp)
  rcases isEmpty_or_nonempty Orb with hO | ⟨⟨o₀⟩⟩
  · refine ⟨1, intS_one, ?_⟩
    unfold FBChart.nab nabValN
    rw [hjet, ← hQ, Fintype.prod_empty, Fintype.prod_empty, RF.jetAt0_one, cc_subst hE0, one_mul]
    refine ReciprocityTheory.ChartRestriction.G.TB.SCPf.cc_expS _ ?_
    rw [MvPowerSeries.constantCoeff_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro b _
    refine constantCoeff_subst_zero (fun q => ?_) hl0
    rw [Subsingleton.elim q.1 0]
    exact MvPowerSeries.constantCoeff_X _
  have hg' : ∀ o ρ, gr o ρ ∈ ExpInt (Y.rawSelf (p o)) V := fun o ρ => by
    rw [← GlobalTheory.T.integralGerm_eq_gaugedFormalGroupLaw_expIntegral C V d _ _ _ (GlobalTheory.T.isIntegralGaugedFormalGroupLaw_selfConjugateSquare C V O dd Y d _ (p o)) (H o).cartH (S o) (t o) (ht o)]
    exact hg o ρ
  choose F hF hFe using fun ρ => exists_plane Y p hs o₀ (fun o => gr o ρ) fun o => hg' o ρ
  refine ⟨∏ ρ, MvPowerSeries.subst
    (fun x : Fin 2 × Fin dd => (MvPowerSeries.X (pl (ρ, x.1), x.2) : PS C n dd)) (F ρ),
    intS_prod _ fun ρ => intS_subst (fun _ => MvPowerSeries.constantCoeff_X _) (fun _ => intS_X _) (hF ρ), ?_⟩
  unfold FBChart.nab nabValN
  rw [hjet, ← hQ, glue pl u Y.ex Y.ex_const _ hl0]
  simp only [hu, hFe, GlobalTheory.T.admissibleRows_value_eq_rowGauge C V d _ _ _ (H _) N _ _ (hk _)]
  rw [← GlobalTheory.T.jetAt0_prod_subst_disjoint_variables C Orb (fun o => Fin N × WV fun _ => I0 o) (Fin N × WVO fun o (_ : Fin 2) => I0 o)
    (fun o x => (x.1, ⟨o, x.2⟩)) (by
      rintro ⟨o, ρ, w⟩ ⟨o', ρ', w'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      rfl)]
  congr 1
  have hR : ∀ ρ : Fin N, MvPowerSeries.HasSubst (fun w : WVO fun o (_ : Fin 2) => I0 o =>
      (MvPowerSeries.X (ρ, w) : MvPowerSeries (Fin N × WVO fun o (_ : Fin 2) => I0 o) C)) := fun ρ =>
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _
  have hT : ∀ o, MvPowerSeries.HasSubst (fun x : Fin N × WV fun _ => I0 o =>
      (MvPowerSeries.X (x.1, ⟨o, x.2⟩) : MvPowerSeries (Fin N × WVO fun o (_ : Fin 2) => I0 o) C)) := fun o =>
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _
  have hrow : ∀ o ρ, rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.rawSelf (p o)).hRow) =
      rowCopy ρ (gr o ρ * mvExp (Y.rawSelf (p o)).hRow) := by
    intro o ρ
    have h0 : MvPowerSeries.constantCoeff (Y.rawSelf (p o)).hRow = 0 := (H o).axes 0 (Or.inl (by simp))
    unfold rowCopy
    rw [MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _),
      subst_mvExp (fun _ => MvPowerSeries.constantCoeff_X _) h0]
  simp only [hrow]
  simp only [← MvPowerSeries.coe_substAlgHom (hR _), ← MvPowerSeries.coe_substAlgHom (hT _), map_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun o _ => Finset.prod_congr rfl fun ρ _ => ?_
  unfold rowCopy
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _) (hR ρ),
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _) (hT o)]
  simp only [MvPowerSeries.subst_X (hR ρ), MvPowerSeries.subst_X (hT o)]
end GlobalTheory.ValSelf

-- Prove2me | solution 1 for GlobalTheory.RowVal.one_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:52.820629+00:00
-- url     : https://prove2.me/submissions/8a53186b-94e8-48be-ba6c-4b13be4010cd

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
import Theorems.hex_9f.hex_fe.Thm_GlobalTheory_RowVal_pairing_sum
import Theorems.hex_bf.hex_e6.Thm_GlobalTheory_RowVal_subst_sum_smul
import Theorems.hex_49.hex_08.Thm_P2M_GlobalTheory_RowVal_subst_prod__24120c69bb05
import Theorems.hex_eb.hex_d6.Thm_P2M_GlobalTheory_RowVal_subst_sum___1730478a8c6f
import Theorems.hex_7c.hex_f2.Thm_GlobalTheory_RowVal_subst_subst
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_RowVal_cc_endP
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_RowVal_intEnd_one
import Theorems.hex_3f.hex_d0.Thm_GlobalTheory_RowVal_subst_two
import Theorems.hex_2b.hex_91.Thm_GlobalTheory_RowVal_hEnd_eq
import Theorems.hex_88.hex_30.Thm_GlobalTheory_RowVal_cc_genVec
import Theorems.hex_10.hex_28.Thm_GlobalTheory_RowVal_lin_genVec
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_RowVal_cc_hL
import Theorems.hex_b9.hex_a5.Thm_GlobalTheory_RowVal_cc_ex
import Theorems.hex_6d.hex_22.Thm_GlobalTheory_RowVal_cc_hRow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_RawChart_van_expPt
import Theorems.hex_7d.hex_74.Thm_Formalism_L2_FormalSeriesBounds_RawChart_van_lin
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_11.Thm_GlobalTheory_ActLimit_TendsS_const
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_MinorShiftJet_subst_mvExp
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_RowLawSquare_intS_subst
import Theorems.hex_85.hex_24.Thm_GlobalTheory_RowLaw_GermRing_intS_subst
import Theorems.hex_e2.hex_14.Thm_GlobalTheory_RowLaw_GermRing_subst_sum_smul
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_RowVal_cc_subst
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_RowVal_intS_prod
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_56.hex_91.Thm_GlobalTheory_RowVal_mvExp_sum
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_RowVal_subst_mvExp
import Theorems.hex_64.hex_25.Thm_GlobalTheory_T_exists_integralEnd_of_action_linearPart
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_T_exists_orthogonal_adjoint_projectors_placePairs
import Theorems.hex_2f.hex_68.Thm_GlobalTheory_T_gauge_biadditive_symm_adjoint_integralEnd
import Theorems.hex_43.hex_24.Thm_GlobalTheory_T_isIntegralGaugedFormalGroupLaw_pairData
import Theorems.hex_c4.hex_48.Thm_P2M_GlobalTheory_JetProd_mvExp_zero__0af1d37e006c
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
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
set_option maxHeartbeats 400000
namespace GlobalTheory.RowVal
theorem _root_.solution (hs : PairsSep Y p) (gr : ∀ o, MvPowerSeries (WV (I o)) C)
    (hg : ∀ o, gr o ∈ ExpInt (Y.raw (p o)) V) :
    ∃ f : MvPowerSeries (Fin dd) C, IntS V f ∧ ∀ (τ : Type) (v : WVO I → τ),
      subst (fun i => subst (genVec Y p v) (un1 (Y.ex i))) (f * mvExp ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0))) =
        ∏ o, subst (fun x : WV (I o) => (X (v ⟨o, x⟩) : MvPowerSeries τ C)) (gr o * mvExp (Y.raw (p o)).hRow) := by
  classical
  have cL : constantCoeff ((Y.k : C) • un1 (Y.B.hL C Y.h Y.w0)) = 0 := by
    rw [constantCoeff_smul, constantCoeff_uncurry, cc_hL, smul_zero]
  have cE : ∀ (τ : Type) (v : WVO I → τ) i, constantCoeff (subst (genVec Y p v) (un1 (Y.ex i))) = 0 :=
    fun τ v i => by rw [cc_subst (cc_genVec Y p v), cc_ex]
  rcases isEmpty_or_nonempty Orb with hO | ⟨⟨o0⟩⟩
  · refine ⟨1, intS_one, fun τ v => ?_⟩
    have hz : ∀ {F : MvPowerSeries (Fin dd) C}, constantCoeff F = 0 →
        subst (fun _ : Fin dd => (0 : MvPowerSeries τ C)) F = 0 := by
      intro F hF
      have hV : Van (∅ : Set τ) (subst (fun _ : Fin dd => (0 : MvPowerSeries τ C)) F) := by
        refine Van.subst Set.univ (fun _ => map_zero _) (fun _ _ _ _ => map_zero _) fun e he => ?_
        have he0 : e = 0 := by
          rw [← Finsupp.support_eq_empty]
          exact Finset.eq_empty_of_forall_notMem fun s hs => he s hs (Set.mem_univ s)
        rw [he0, coeff_zero_eq_constantCoeff_apply, hF]
      ext μ
      exact hV μ fun _ _ h => h
    have e0 : genVec Y p v = fun _ => 0 := by
      funext j
      simp [genVec]
    have e1 : (fun i => subst (genVec Y p v) (un1 (Y.ex i))) = fun _ => 0 := by
      funext i
      rw [e0, hz (cc_ex Y i)]
    rw [one_mul, subst_mvExp (cE τ v) cL, e1, hz cL, mvExp_zero']
    simp
  obtain ⟨M, hadj, hfix, hkill, himg⟩ := GlobalTheory.T.exists_orthogonal_adjoint_projectors_placePairs C V O dd Y d Orb I p hs
  have hX := GlobalTheory.T.isIntegralGaugedFormalGroupLaw_pairData C V O dd Y d (I o0) (p o0)
  obtain ⟨W, W', hW, hW', aW, hL⟩ := GlobalTheory.T.exists_integralEnd_of_action_linearPart C V O dd Y d (I o0) (p o0) Y.w0
  obtain ⟨c0, cadd, cmul, cz, cb, cs, cadj⟩ := GlobalTheory.T.gauge_biadditive_symm_adjoint_integralEnd C V d (I o0) (Fin dd) (Y.raw (p o0)) hX
  have aM : ∀ o g, IsEnd (Y.raw (p o0)) V (M o g) (M o (1 - g)) := by
    intro o g
    fin_cases g
    · exact (hadj o).1
    · exact (hadj o).2
  have iM : ∀ o g, IntEnd (Y.raw (p o0)) V (M o g) := fun o g => (aM o g).1
  have mext : ∀ {A B : Matrix (Fin dd) (Fin dd) C}, (∀ v, A.mulVec v = B.mulVec v) → A = B := fun h =>
    Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)
  have uW : ∀ o g c, W.mulVec ((p o).u g c) = (p o).em g ((p o).ty g c) Y.w0 • (p o).u g c :=
    fun o g c => by rw [hW, (p o).u_eig]
  have uW' : ∀ o g c, W'.mulVec ((p o).u g c) = (p o).em g ((p o).ty g c) (star Y.w0) • (p o).u g c :=
    fun o g c => by rw [hW', (p o).u_eig]
  have orth : ∀ o g o' g', (o, g) ≠ (o', g') → M o g * (W * M o' g') = 0 := by
    intro o g o' g' hne
    refine mext fun v => ?_
    obtain ⟨b, hb⟩ := himg o' g' v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, uW, hkill o g o' g' _ hne]
    simp
  have tr : ∀ o, W * M o 1 + W' * M o 1 = M o 1 := by
    intro o
    refine mext fun v => ?_
    obtain ⟨b, hb⟩ := himg o 1 v
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, uW, uW', ← Finset.sum_add_distrib, ← smul_add,
      ← add_smul, ← map_add, Y.halfIntegralGenerator_add_conj_eq_one, map_one, one_smul]
  have key := pairing_sum (logInt V (Fin dd)) (IntEnd (Y.raw (p o0)) V) (hEnd (Y.raw (p o0)))
    (IsEnd (Y.raw (p o0)) V) c0 (intEnd_one hX) cadd cmul cz cb cs cadj M W W' iM aW.1 aW.2.1 aW aM orth tr
  set e := ∑ x : Orb × Fin 2, M x.1 x.2 with he
  set D := ∑ o, hEnd (Y.raw (p o0)) (M o 0) (M o 1) - hEnd (Y.raw (p o0)) e (W * e) with hD
  have kD : (Y.k : C) • D ∈ logInt V (Fin dd) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem key _
  choose F hF hFe using hg
  have iF : ∀ o, IntS V (subst (fun s : Fin 2 × Fin dd => endP (Y.raw (p o0)) (M o s.1)
      (X : Fin dd → MvPowerSeries (Fin dd) C) s.2) (F o)) := fun o =>
    intS_subst (a := fun s : Fin 2 × Fin dd => endP (Y.raw (p o0)) (M o s.1)
      (X : Fin dd → MvPowerSeries (Fin dd) C) s.2) (fun s => cc_endP hX (M o s.1) s.2) (fun s => iM o s.1 s.2) (hF o)
  refine ⟨(∏ o, subst (fun s : Fin 2 × Fin dd => endP (Y.raw (p o0)) (M o s.1)
    (X : Fin dd → MvPowerSeries (Fin dd) C) s.2) (F o)) * mvExp ((Y.k : C) • D),
    intS_mul (intS_prod _ iF) kD.2, fun τ v => ?_⟩
  have hZ := cc_genVec Y p v
  have hE := cE τ v
  have hEs := hasSubst_of_constantCoeff_zero hE
  have cU : ∀ o (x : WV (I o)), constantCoeff (X (v ⟨o, x⟩) : MvPowerSeries τ C) = 0 := fun o x => constantCoeff_X _
  have two : ∀ (A : Fin 2 → Matrix (Fin dd) (Fin dd) C) (f : MvPowerSeries (Fin 2 × Fin dd) C),
      subst (fun i => subst (genVec Y p v) (un1 (Y.ex i)))
        (subst (fun s : Fin 2 × Fin dd => endP (Y.raw (p o0)) (A s.1) (X : Fin dd → MvPowerSeries (Fin dd) C) s.2) f) =
      subst (fun s : Fin 2 × Fin dd => subst (fun x => ∑ w : WVO I,
        (A s.1).mulVec ((p w.1).u w.2.1 w.2.2) x • (X (v w) : MvPowerSeries τ C)) (un1 (Y.ex s.2))) f := by
    intro A f
    have := subst_two hX A hZ f
    simp only [lin_genVec] at this
    exact this
  have proj : ∀ o (f : MvPowerSeries (Fin 2 × Fin dd) C),
      subst (fun i => subst (genVec Y p v) (un1 (Y.ex i)))
        (subst (fun s : Fin 2 × Fin dd => endP (Y.raw (p o0)) (M o s.1) (X : Fin dd → MvPowerSeries (Fin dd) C) s.2) f) =
      subst (fun x : WV (I o) => (X (v ⟨o, x⟩) : MvPowerSeries τ C))
        (subst (fun s : Fin 2 × Fin dd => (Y.raw (p o)).expPt s.1 s.2) f) := by
    intro o f
    rw [two (M o), subst_subst (fun s : Fin 2 × Fin dd => ((Y.raw (p o)).van_expPt (cc_ex Y) s.1 s.2).const) (cU o)]
    congr 1
    funext ⟨g, i⟩
    unfold RawChart.expPt
    rw [subst_subst (fun i => (RawChart.van_lin g _).const) (cU o)]
    congr 1
    funext x
    rw [subst_sum_smul (cU o), Fintype.sum_sigma, Finset.sum_eq_single o, Fintype.sum_sigma, Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [subst_X (hasSubst_of_constantCoeff_zero (cU o))]
      dsimp only
      rw [hfix]
      rfl
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp only
      rw [hkill o g o g' c (by simp [Ne.symm hg'])]
      simp
    · simp
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun w _ => ?_
      dsimp only
      rw [hkill o g o' w.1 w.2 (by simp [Ne.symm ho'])]
      simp
    · simp
  have eu : ∀ w : WVO I, e.mulVec ((p w.1).u w.2.1 w.2.2) = (p w.1).u w.2.1 w.2.2 := by
    intro w
    rw [he, Matrix.sum_mulVec, Finset.sum_eq_single (w.1, w.2.1), hfix]
    · intro x _ hx
      exact hkill x.1 x.2 _ _ _ hx
    · simp
  have same : subst (fun i => subst (genVec Y p v) (un1 (Y.ex i))) (hEnd (Y.raw (p o0)) e (W * e)) =
      subst (fun i => subst (genVec Y p v) (un1 (Y.ex i))) (hEnd (Y.raw (p o0)) 1 W) := by
    rw [hEnd_eq e (W * e), hEnd_eq 1 W, two ![e, W * e], two ![1, W]]
    congr 1
    funext ⟨g, i⟩
    fin_cases g
    · simp [eu]
    · simp [eu, ← Matrix.mulVec_mulVec]
  have hrow : ∀ o, (Y.k : C) • subst (fun i => subst (genVec Y p v) (un1 (Y.ex i)))
      (hEnd (Y.raw (p o0)) (M o 0) (M o 1)) =
      subst (fun x : WV (I o) => (X (v ⟨o, x⟩) : MvPowerSeries τ C)) (Y.raw (p o)).hRow := by
    intro o
    have e2 : ![M o 0, M o 1] = M o := by
      funext g
      fin_cases g <;> rfl
    rw [hEnd_eq (M o 0) (M o 1), e2, proj o, RawChart.hRow, subst_smul (hasSubst_of_constantCoeff_zero (cU o))]
    rfl
  rw [mul_assoc, ← mvExp_add kD.1 cL, subst_mul hEs, subst_mvExp hE (by rw [map_add, kD.1, cL, add_zero]),
    subst_prod' hE, subst_add hEs, subst_smul hEs, subst_smul hEs, hL, hD, subst_sub hEs, same, ← smul_add,
    sub_add_cancel, subst_sum'' hE, Finset.smul_sum]
  simp only [hrow]
  rw [mvExp_sum _ fun o => by rw [cc_subst (cU o), cc_hRow], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [subst_mul (hasSubst_of_constantCoeff_zero (cU o)), subst_mvExp (cU o) (cc_hRow Y p o), proj o, ← hFe o]
end GlobalTheory.RowVal

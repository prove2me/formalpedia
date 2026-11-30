-- Prove2me | solution 1 for GlobalTheory.RowVal.pairing_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:59:15.5591+00:00
-- url     : https://prove2.me/submissions/6ccfa2b0-9932-4cfa-8841-bda2cc6fb531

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
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace GlobalTheory.RowVal
theorem _root_.solution {R G : Type} [Ring R] [AddCommGroup G] (N : AddSubgroup G) (IE : R → Prop) (H : R → R → G)
    (Adj : R → R → Prop) (h0 : IE 0) (h1 : IE 1) (hadd : ∀ A B, IE A → IE B → IE (A + B))
    (hmul : ∀ A B, IE A → IE B → IE (A * B)) (hz : ∀ A, H A 0 = 0 ∧ H 0 A = 0)
    (hb : ∀ A A' B, IE A → IE A' → IE B → H A B + H A' B - H (A + A') B ∈ N ∧ H B A + H B A' - H B (A + A') ∈ N)
    (hs : ∀ A B, IE A → IE B → H B A - H A B ∈ N)
    (hadj : ∀ M M' A B, Adj M M' → IE A → IE B → H (M * A) B - H A (M' * B) ∈ N)
    {Orb : Type} [Fintype Orb] (M : Orb → Fin 2 → R) (W W' : R) (hM : ∀ o g, IE (M o g)) (hW : IE W) (hW' : IE W')
    (aW : Adj W W') (aM : ∀ o g, Adj (M o g) (M o (1 - g)))
    (orth : ∀ o g o' g', (o, g) ≠ (o', g') → M o g * (W * M o' g') = 0)
    (tr : ∀ o, W * M o 1 + W' * M o 1 = M o 1) :
    ∑ o, H (M o 0) (M o 1) - H (∑ x : Orb × Fin 2, M x.1 x.2) (W * ∑ x : Orb × Fin 2, M x.1 x.2) ∈ N := by
  classical
  set q := QuotientAddGroup.mk' N with hq
  have qe : ∀ a b : G, a - b ∈ N → q a = q b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 h
  have b1 : ∀ A A' B, IE A → IE A' → IE B → q (H (A + A') B) = q (H A B) + q (H A' B) := fun A A' B a a' b => by
    rw [← map_add, qe _ _ (hb A A' B a a' b).1]
  have b2 : ∀ A A' B, IE A → IE A' → IE B → q (H B (A + A')) = q (H B A) + q (H B A') := fun A A' B a a' b => by
    rw [← map_add, qe _ _ (hb A A' B a a' b).2]
  have ies : ∀ (s : Finset (Orb × Fin 2)) (A : Orb × Fin 2 → R), (∀ i, IE (A i)) → IE (∑ i ∈ s, A i) := by
    intro s A hA
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hA a) ih
  have s1 : ∀ (s : Finset (Orb × Fin 2)) (A : Orb × Fin 2 → R) (B : R), (∀ i, IE (A i)) → IE B →
      q (H (∑ i ∈ s, A i) B) = ∑ i ∈ s, q (H (A i) B) := by
    intro s A B hA hB
    induction s using Finset.induction_on with
    | empty => simp [(hz B).2]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, b1 _ _ _ (hA a) (ies s A hA) hB, ih]
  have s2 : ∀ (s : Finset (Orb × Fin 2)) (A : Orb × Fin 2 → R) (B : R), (∀ i, IE (A i)) → IE B →
      q (H B (∑ i ∈ s, A i)) = ∑ i ∈ s, q (H B (A i)) := by
    intro s A B hA hB
    induction s using Finset.induction_on with
    | empty => simp [(hz B).1]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, b2 _ _ _ (hA a) (ies s A hA) hB, ih]
  have hWM : ∀ x : Orb × Fin 2, IE (W * M x.1 x.2) := fun x => hmul _ _ hW (hM _ _)
  rw [← QuotientAddGroup.eq_zero_iff]
  change q _ = 0
  rw [map_sub, map_sum, Finset.mul_sum, s1 _ _ _ (fun x => hM x.1 x.2) (ies _ _ hWM), sub_eq_zero,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  have one : ∀ g : Fin 2, q (H (M o g) (∑ x : Orb × Fin 2, W * M x.1 x.2)) = q (H (M o g) (W * M o (1 - g))) := by
    intro g
    rw [s2 _ _ _ hWM (hM o g), Finset.sum_eq_single (o, 1 - g)]
    · intro x _ hx
      have e := qe _ _ (hadj _ _ 1 (W * M x.1 x.2) (aM o g) h1 (hWM x))
      rw [mul_one, orth o (1 - g) x.1 x.2 (Ne.symm hx), (hz 1).1, map_zero] at e
      exact e
    · simp
  rw [Fin.sum_univ_two, one, one]
  have e10 : (1 - 0 : Fin 2) = 1 := by decide
  have e11 : (1 - 1 : Fin 2) = 0 := by decide
  rw [e10, e11, qe _ _ (hs (W * M o 0) (M o 1) (hmul _ _ hW (hM _ _)) (hM _ _)),
    qe _ _ (hadj W W' (M o 0) (M o 1) aW (hM _ _) (hM _ _)),
    ← b2 _ _ _ (hmul _ _ hW (hM _ _)) (hmul _ _ hW' (hM _ _)) (hM _ _), tr]
end GlobalTheory.RowVal

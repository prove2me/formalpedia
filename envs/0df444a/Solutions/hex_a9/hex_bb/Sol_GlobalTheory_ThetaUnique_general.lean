-- Prove2me | solution 1 for GlobalTheory.ThetaUnique.general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:21.5594+00:00
-- url     : https://prove2.me/submissions/c84e5f3c-1f09-44f4-a9f4-a76bbda060a0

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirstStatement
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMemberStatement
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEqStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_3b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegreeStatement
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembersStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescendsStatement
import Definitions.hex_56.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairingStatement
import Definitions.hex_91.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniqueness
import Theorems.hex_c1.hex_89.Thm_GlobalTheory_ThetaUnique_image_eq_tmul
import Theorems.hex_26.hex_80.Thm_GlobalTheory_ThetaUnique_range_eq
import Theorems.hex_c8.hex_77.Thm_GlobalTheory_ThetaUnique_exists_intw
import Theorems.hex_85.hex_fc.Thm_GlobalTheory_ThetaUnique_comm_left
import Theorems.hex_0c.hex_f3.Thm_GlobalTheory_ThetaUnique_comm_right
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_ThetaUnique_range_comm
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_ThetaUnique_Intw_sub_smul
import Theorems.hex_52.hex_02.Thm_GlobalTheory_ThetaUnique_exists_isHW
import Theorems.hex_8f.hex_60.Thm_GlobalTheory_ThetaUnique_discrete_series_gk_admissible_irreducible
import Theorems.hex_ed.hex_03.Thm_GlobalTheory_ThetaUnique_jointHW_shape
import Theorems.hex_35.hex_9a.Thm_GlobalTheory_ThetaUnique_jointHW_line
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_comm
import Theorems.hex_33.hex_86.Thm_GlobalTheory_FockAlg_HarmStable_DegZero_comm
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_exists_injective_intertwiner_of_lowest_type
import Theorems.hex_8a.hex_fa.Thm_GlobalTheory_T_exists_jointHarm_highestWeight_and_map_mem_genSub
import Theorems.hex_33.hex_67.Thm_GlobalTheory_T_exists_unitary_harishChandra_discreteSeries
import Theorems.hex_0a.hex_f8.Thm_GlobalTheory_T_fockModel_dualPair_casimir_apply
import Theorems.hex_32.hex_58.Thm_GlobalTheory_T_fock_minimal_KType_second_member
import Theorems.hex_32.hex_fd.Thm_GlobalTheory_T_jointShape_unique_and_degW_eq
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnique
namespace GlobalTheory.ThetaUnique
theorem _root_.solution (X : ProvA) (h2 : admH2 X) (hD : DiscreteSeriesBlattner X) (h5 : admQ5 X) (h7 : admQ7) (h8 : admQ8)
    {p q r s : ℕ} (hn : 1 ≤ p + q) (hM : 1 ≤ r + s) {lam : Ix p q → ℚ} {lam' : Ix r s → ℚ}
    (hp : IsParam lam) (hp' : IsParam lam') (hg : GapGt lam (((p + q : ℕ) : ℝ) ^ 3))
    (hg' : GapGt lam' (((r + s : ℕ) : ℝ) ^ 3))
    (hs : JointShape p q r s (blattner lam) (blattner lam'))
    (hfl : ∀ μ v, IsHW (X.ds p q lam).HK.act μ v →
      degW (cPair r s) (blattner lam) ≤ degW (cPair r s) μ)
    (hfl' : ∀ μ v, IsHW (X.ds r s lam').HK.act μ v →
      degW (cPair p q) (blattner lam') ≤ degW (cPair p q) μ)
    (hnum : normSq lam' - rhoSq (r + s) = normSq lam - rhoSq (p + q) -
      ((p + q : ℕ) : ℚ) * ((r + s : ℕ) : ℚ) * (((r + s : ℕ) : ℚ) - ((p + q : ℕ) : ℚ)) / 4)
    (hi : ARi X lam lam') (hii : ARii X lam lam') :
    ARiiiUp X lam lam' ∧ ARiiiDown X lam lam' ∧ ARiiiLine X lam lam' := by
  obtain ⟨hA, hI⟩ := discrete_series_gk_admissible_irreducible X h5 hn lam
  obtain ⟨hA', hI'⟩ := discrete_series_gk_admissible_irreducible X h5 hM lam'
  obtain ⟨hr, hc, -⟩ := hD p q lam hp
  obtain ⟨hr', hc', -⟩ := hD r s lam' hp'
  obtain ⟨v, hv⟩ := exists_isHW _ hr
  obtain ⟨v', hv'⟩ := exists_isHW _ hr'
  obtain ⟨Φ₀, hΦ₀⟩ := hi.1
  have hnumC : ((normSq lam' - rhoSq (r + s) : ℚ) : ℂ) = ((normSq lam - rhoSq (p + q) : ℚ) : ℂ) -
      ((p + q : ℕ) : ℂ) * ((r + s : ℕ) : ℂ) * (((r + s : ℕ) : ℂ) - ((p + q : ℕ) : ℂ)) / 4 := by
    rw [hnum]; push_cast; ring
  have keyU : ∀ Φ, JointHW (X.fock p q r s) (blattner lam) (blattner lam') Φ →
      ∀ (M : GKMod r s) (f : Pol p q r s →ₗ[ℂ] (X.ds p q lam).HK.V ⊗[ℂ] M.V),
        Intw (X.ds p q lam).HK M f → f Φ = 0 → f = 0 := by
    intro Φ hΦ M f hf h0
    by_contra hne
    obtain ⟨⟨μ', P, hJ, hP, hP', hfP⟩, -⟩ := GlobalTheory.T.exists_jointHarm_highestWeight_and_map_mem_genSub p q r s _ M f hI hA hf hne _ ⟨v, hv⟩ hfl
    have := (GlobalTheory.T.jointShape_unique_and_degW_eq p q r s _ _ _ _ (jointHW_shape X h2 hJ hP hP') hs).1.1 rfl
    subst this
    obtain ⟨c, rfl⟩ := jointHW_line X h2 hJ hP hP' hΦ
    exact hfP (by rw [map_smul, h0, smul_zero])
  have keyD : ∀ Φ, JointHW (X.fock p q r s) (blattner lam) (blattner lam') Φ →
      ∀ (M : GKMod p q) (f : Pol p q r s →ₗ[ℂ] M.V ⊗[ℂ] (X.ds r s lam').HK.V),
        Intw M (X.ds r s lam').HK f → f Φ = 0 → f = 0 := by
    intro Φ hΦ M f hf h0
    by_contra hne
    obtain ⟨⟨μ, P, hJ, hP, hP', hfP⟩, -⟩ := GlobalTheory.T.fock_minimal_KType_second_member p q r s M _ f hI' hA' hf hne _ ⟨v', hv'⟩ hfl'
    have := (GlobalTheory.T.jointShape_unique_and_degW_eq p q r s _ _ _ _ (jointHW_shape X h2 hJ hP hP') hs).1.2 rfl
    subst this
    obtain ⟨c, rfl⟩ := jointHW_line X h2 hJ hP hP' hΦ
    exact hfP (by rw [map_smul, h0, smul_zero])
  refine ⟨fun MM f hf hne => ⟨?_, fun Φ hΦ => ⟨fun h0 => hne (keyU Φ hΦ _ f hf h0), fun f' hf' h => ?_⟩⟩,
    fun MM f hf hne => ⟨?_, fun Φ hΦ => ⟨fun h0 => hne (keyD Φ hΦ _ f hf h0), fun f' hf' h => ?_⟩⟩, ?_⟩
  · obtain ⟨u, hu, hfu, hcu⟩ := image_eq_tmul (a₁ := fockAct1 p q r s) (a₂ := fockAct2 p q r s) _ MM.M hr hv
      (hc v) hΦ₀.2.1.2 hΦ₀.2.2.1.2 (GlobalTheory.T.fockModel_dualPair_casimir_apply p q r s Φ₀) f hf.1 hf.2
    have hu0 : u ≠ 0 := fun h0 => hne (keyU Φ₀ hΦ₀ _ f hf (by rw [hfu, h0, TensorProduct.tmul_zero]))
    obtain ⟨B, hB⟩ := GlobalTheory.T.exists_unitary_harishChandra_discreteSeries r s _ (X.ds r s lam')
    have hU := GlobalTheory.T.exists_injective_intertwiner_of_lowest_type h7 h8 r s lam' hp' hg' MM B u
    rw [hB] at hU
    obtain ⟨e, he, hev, hea⟩ := hU v' ⟨hu0, hu⟩ hv' (by rw [hcu, hnumC]) (hc' v') hI'
    refine ⟨LinearMap.range e, ?_, LinearEquiv.ofInjective e he, fun Z x => hea Z x, ?_⟩
    · rintro Z _ ⟨x, rfl⟩; exact ⟨_, hea Z x⟩
    · exact range_eq (a₁ := fockAct1 p q r s) (a₂ := fockAct2 p q r s) _ hI MM.M _ hI'
        (fun M f h1 h2 => keyU Φ₀ hΦ₀ M f ⟨h1, h2⟩) f hf.1 hf.2 e hea hv.1 hv'.1 (by rw [hev, hfu])
  · have := keyU Φ hΦ _ _ (Intw.sub_smul hf' hf 1) (by simp [h])
    simpa [sub_eq_zero] using this
  · have hf1 := fun Z => comm_left (hf.1 Z)
    have hf2 := fun Z => comm_right (hf.2 Z)
    have hcas := GlobalTheory.T.fockModel_dualPair_casimir_apply p q r s Φ₀
    obtain ⟨u, hu, hfu, hcu⟩ := image_eq_tmul (a₁ := fockAct2 p q r s) (a₂ := fockAct1 p q r s)
      (κ := -(((p + q : ℕ) : ℂ) * ((r + s : ℕ) : ℂ) * (((r + s : ℕ) : ℂ) - ((p + q : ℕ) : ℂ)) / 4))
      _ MM.M hr' hv' (hc' v') hΦ₀.2.2.1.2 hΦ₀.2.1.2 (by rw [hcas, neg_smul]; abel) _ hf2 hf1
    have hu0 : u ≠ 0 := fun h0 => hne (keyD Φ₀ hΦ₀ _ f hf (by
      rw [h0, TensorProduct.tmul_zero] at hfu
      exact (TensorProduct.comm ℂ _ _).map_eq_zero_iff.1 hfu))
    obtain ⟨B, hB⟩ := GlobalTheory.T.exists_unitary_harishChandra_discreteSeries p q _ (X.ds p q lam)
    have hU := GlobalTheory.T.exists_injective_intertwiner_of_lowest_type h7 h8 p q lam hp hg MM B u
    rw [hB] at hU
    obtain ⟨e, he, hev, hea⟩ := hU v ⟨hu0, hu⟩ hv (by rw [hcu, hnumC]; congr 1; ring) (hc v) hI
    refine ⟨LinearMap.range e, ?_, LinearEquiv.ofInjective e he, fun Z x => hea Z x, ?_⟩
    · rintro Z _ ⟨x, rfl⟩; exact ⟨_, hea Z x⟩
    · refine range_comm _ (range_eq (a₁ := fockAct2 p q r s) (a₂ := fockAct1 p q r s) _ hI' MM.M _ hI
        (fun M g h1 h2 h0 => ?_) _ hf2 hf1 e hea hv'.1 hv.1 (by rw [hev, hfu]))
      have := keyD Φ₀ hΦ₀ M _ ⟨fun Z => comm_right (h2 Z), fun Z => comm_left (h1 Z)⟩ (by simp [h0])
      exact LinearMap.ext fun P =>
        (TensorProduct.comm ℂ _ _).map_eq_zero_iff.1 (LinearMap.congr_fun this P)
  · have := keyD Φ hΦ _ _ (Intw.sub_smul hf' hf 1) (by simp [h])
    simpa [sub_eq_zero] using this
  · obtain ⟨Tm, -, hT, x₀, y₀, h0⟩ := hii Φ₀ hΦ₀
    obtain ⟨f₀, hf₀, hne⟩ := exists_intw _ _ _ hA Tm hT Φ₀ x₀ y₀ h0
    refine ⟨f₀, hf₀, fun h => hne (by simp [h]), fun f hf => ?_⟩
    obtain ⟨u₀, hu₀, hfu₀, -⟩ := image_eq_tmul (a₁ := fockAct1 p q r s) (a₂ := fockAct2 p q r s) _ _ hr hv
      (hc v) hΦ₀.2.1.2 hΦ₀.2.2.1.2 (GlobalTheory.T.fockModel_dualPair_casimir_apply p q r s Φ₀) f₀ hf₀.1 hf₀.2
    obtain ⟨u, hu, hfu, -⟩ := image_eq_tmul (a₁ := fockAct1 p q r s) (a₂ := fockAct2 p q r s) _ _ hr hv
      (hc v) hΦ₀.2.1.2 hΦ₀.2.2.1.2 (GlobalTheory.T.fockModel_dualPair_casimir_apply p q r s Φ₀) f hf.1 hf.2
    have hu0 : u₀ ≠ 0 := fun h => hne (by rw [hfu₀, h, TensorProduct.tmul_zero])
    obtain ⟨c, hcu⟩ := (finrank_eq_one_iff_of_nonzero' ⟨u₀, hu₀⟩
      (fun h => hu0 (congrArg Subtype.val h))).1 hr' ⟨u, hu⟩
    have hcu' : c • u₀ = u := congrArg Subtype.val hcu
    refine ⟨c, sub_eq_zero.1 (keyU Φ₀ hΦ₀ _ _ (Intw.sub_smul hf hf₀ c) ?_)⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hfu, hfu₀, ← hcu', TensorProduct.tmul_smul, sub_self]
end GlobalTheory.ThetaUnique

-- Prove2me | solution 1 for GlobalTheory.GalTheta.gal_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:19:04.339372+00:00
-- url     : https://prove2.me/submissions/1e662a08-b4ac-4476-8ec6-503f97d9553c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountableStatement
import Definitions.hex_36.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructureStatement
import Definitions.hex_98.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumnsStatement
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignedTranslationAddSelfDualLatticeStatement
import Definitions.hex_c2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverageStatement
import Definitions.hex_9d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFourStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNsmulPaddedLatticeMemBasisProductStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedTorsionLiftDeeperLevelStatement
import Definitions.hex_34.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedPointChangeOfRationalBasisStatement
import Definitions.hex_d2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevelStatement
import Definitions.hex_6c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariantStatement
import Definitions.hex_27.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPoints
import Theorems.hex_f4.hex_48.Thm_GlobalTheory_GalTheta_gal_top
import Theorems.hex_c8.hex_fe.Thm_GlobalTheory_GalTheta_cj_neg_one_zpow
import Theorems.hex_3b.hex_6e.Thm_GlobalTheory_GalTheta_fnConj_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_54.Thm_GlobalTheory_GalTheta_Hf_nsmul_left
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_GalTheta_Hf_nsmul_right
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_96.hex_a0.Thm_GlobalTheory_GalTheta_differentiable_U
import Theorems.hex_d4.hex_a9.Thm_GlobalTheory_GalTheta_differentiable_comb
import Theorems.hex_6d.hex_7b.Thm_GlobalTheory_T_exists_complexEndomorphism_eq_on_countable
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_T_inducedType_thetaGenusOne_permutes
import Theorems.hex_5f.hex_94.Thm_GlobalTheory_T_thetaOddPrimePhase_conj_invariant
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.GalTheta
namespace GlobalTheory.GalTheta
theorem _root_.solution : ∀ D : D7, gal D := by
  intro D cc δ hc M ρ hK hD N N' L L' hL hL' k c t e₀ x x' m₀ he hm hx ht hA hG hU
  obtain ⟨s, b, a, a', hb, ha, hxa, hxa', haa⟩ := hA
  obtain ⟨σ, hσ⟩ := GlobalTheory.T.exists_complexEndomorphism_eq_on_countable M ρ
    ((⋃ τ, Set.range (embT D τ)) ∪ Set.range D.host.φ₀ ∪
      {g2 (lamOf D cc δ), g3 (lamOf D cc δ), wdPh D (tor0 D cc δ) x} ∪
      Set.range (fun j => wpF (lamOf D cc δ) (a j / ((2 * m₀ : ℕ) : ℂ))) ∪
      Set.range (fun j => wpD (lamOf D cc δ) (a j / ((2 * m₀ : ℕ) : ℂ))) ∪
      Set.range (TaylorLogMetric.taylor D (comb D (tor0 D cc δ) c t e₀)) ∪
      Set.range (TaylorLogMetric.taylor D (U D (tor0 D cc δ) x (comb D (tor0 D cc δ) c t e₀)))) (by
      haveI : Countable D.host.E := Countable.of_equiv _ (Module.finBasis ℚ D.host.E).equivFun.toEquiv.symm
      simp only [Set.countable_union]
      refine ⟨⟨⟨⟨⟨⟨Set.countable_iUnion fun _ => Set.countable_range _, Set.countable_range _⟩, ?_⟩,
        Set.countable_range _⟩, Set.countable_range _⟩, Set.countable_range _⟩, Set.countable_range _⟩
      exact (Set.toFinite _).countable)
  have hlam : lamConj ⊤ σ (lamOf D cc δ) = lamConj M ρ (lamOf D cc δ) := by
    have h2 := hσ (g2 (lamOf D cc δ)) (by simp) hD.2.1
    have h3 := hσ (g3 (lamOf D cc δ)) (by simp) hD.2.2
    unfold cj at h2 h3
    unfold lamConj
    rw [h2, h3]
  have htor : torConj D (tor0 D cc δ) ⊤ σ = torConj D (tor0 D cc δ) M ρ := by
    have h : (fun τ y => σ (TaylorLogMetric.liftM ⊤ ((tor0 D cc δ).emb τ y))) =
        fun τ y => ρ (TaylorLogMetric.liftM M ((tor0 D cc δ).emb τ y)) := by
      funext τ y
      exact hσ (embT D τ y) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨τ, y, rfl⟩)))))))
        (hD.1 τ y)
    unfold torConj
    rw [h]
    exact congrArg _ hlam
  have hK' : FixK D ⊤ σ := fun y => ⟨trivial, (hσ _ (by simp) (hK y).1).trans (hK y).2⟩
  have hfn : ∀ F : VC D N N' → ℂ, (∀ α, cj ⊤ σ (TaylorLogMetric.taylor D F α) = cj M ρ (TaylorLogMetric.taylor D F α)) →
      fnConj D ⊤ σ F = fnConj D M ρ F := by
    intro F hF
    funext z
    exact tsum_congr fun α => congrArg (· * mono D α z) (hF α)
  have hA' : AdpV D (tor0 D cc δ) ⊤ σ L L' (2 * m₀) x x' := by
    refine ⟨s, b, a, a', hb, ha, hxa, by rw [htor]; exact hxa', fun j => ?_⟩
    have h := haa j
    unfold Adp1 StarPt at h ⊢
    change _ ∧ _ ∈ lamConj ⊤ σ (lamOf D cc δ) ∨ _ ∧ _ ∉ lamConj ⊤ σ (lamOf D cc δ) ∧ _ ∧ _ ∧
      wpF (lamConj ⊤ σ (lamOf D cc δ)) _ = _ ∧ wpD (lamConj ⊤ σ (lamOf D cc δ)) _ = _
    rw [hlam]
    rcases h with h | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, trivial, trivial, h5.trans (hσ _ ?_ h3).symm, h6.trans (hσ _ ?_ h4).symm⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  obtain ⟨h1, h2⟩ := gal_top D cc δ hc σ hK' L L' hL hL' c t e₀ x x' m₀ he hm hx ht hA'
  rw [hfn _ (fun α => hσ _ (Or.inr ⟨α, rfl⟩) (hU α)), hfn _ (fun α => hσ _ (Or.inl (Or.inr ⟨α, rfl⟩)) (hG α)),
    htor] at h1
  rw [htor] at h2
  have hd := differentiable_U D (tor0 D cc δ) x (differentiable_comb D (tor0 D cc δ) c t he.1)
  refine ⟨h1, fun hw => ?_, fun p hp hp2 ⟨j, hj⟩ => ?_⟩
  · have h3 := (hσ _ (by simp) hw).symm.trans h2
    refine ⟨h3, ?_⟩
    unfold Wd
    rw [fnConj_mul D M ρ _ hw _ hd hU, h1, h3]
  · obtain ⟨-, -, -, -, -, -, hq⟩ := GlobalTheory.T.theta_space_selfDual_pair_at_most_line D (GlobalTheory.T.inducedType_thetaGenusOne_permutes D).1 cc δ hc N N' (La D (tor0 D cc δ) L L')
      (Or.inr ⟨L, L', hL, hL', rfl⟩)
    obtain ⟨m, hmq⟩ := hq _ hj
    have hpq : (p : ℝ) ^ (2 * j) * qH D (tor0 D cc δ) x = (m : ℝ) := by
      rw [← hmq]
      unfold qH
      rw [Hf_nsmul_left, Hf_nsmul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      push_cast
      ring
    obtain ⟨h4, h5⟩ := GlobalTheory.T.thetaOddPrimePhase_conj_invariant D _ _ N N' x x' σ p (2 * j) m hp hp2 hpq h2
    unfold Wop
    rw [h4, h5, fnConj_mul D M ρ _ (cj_neg_one_zpow M ρ m).1 _ hd hU, h1, (cj_neg_one_zpow M ρ m).2]
end GlobalTheory.GalTheta

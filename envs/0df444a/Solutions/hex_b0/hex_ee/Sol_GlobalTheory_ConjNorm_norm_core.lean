-- Prove2me | solution 1 for GlobalTheory.ConjNorm.norm_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:16.580509+00:00
-- url     : https://prove2.me/submissions/28400253-d089-4c8a-a81a-1bbaf37620d8

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_bc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPointsStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPointsStatement
import Definitions.hex_48.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisDataExistsStatement
import Definitions.hex_2e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHermSesqOf
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_17.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalRealBasisComplexCoordinatesStatement
import Definitions.hex_69.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalProductThetaMemThetaSpaceStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProdStatement
import Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLatticeStatement
import Definitions.hex_5e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMapStatement
import Definitions.hex_f4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareEvenThetaConjugateLatticeStatement
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumNormConjCmPointsAllEmbeddings
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_29.hex_39.Thm_GlobalTheory_ConjNorm_unitary_all
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_18.hex_79.Thm_GlobalTheory_T_exists_selfDual_pair_galoisConjugate_homLattice
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_T_halfPeriodTheta_differentiable_and_signedTranslate_invariant
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_T_idealPeriodLattice_of_curveDatum
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_T_inducedType_thetaGenusOne_permutes
import Theorems.hex_d6.hex_67.Thm_GlobalTheory_T_meanSquare_orthoProductTheta_eq_prod
import Theorems.hex_dd.hex_f6.Thm_GlobalTheory_T_orthonormalBasis_galois_map
import Theorems.hex_ba.hex_c2.Thm_GlobalTheory_T_orthonormalProductTheta_mem_thetaSpace
import Theorems.hex_e3.hex_79.Thm_GlobalTheory_T_orthonormal_realBasis_complex_coordinates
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
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjNorm
namespace GlobalTheory.ConjNorm
theorem _root_.solution (D : D7) (σ : D.host.E ≃ₐ[ℚ] D.host.E)
    (hσ : ∀ a : D.host.K, σ (a : D.host.E) = (a : D.host.E))
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ) (t0 : ℂ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0)
    {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (hL : SD D L) (hL' : SD D L')
    (G : VC D N N' → ℂ) (hG : ThetaVectorUpToUnits D (torTw D σ cc δ) t0 L L' G) :
    G ∈ Th D (torTw D σ cc δ) L L' ∧ ∀ x, normSq D (torTw D σ cc δ) (La D (torTw D σ cc δ) L L')
      (U D (torTw D σ cc δ) x G) = nrm1Sq (lamOf D cc δ) (GL3Theta.th0 (lamOf D cc δ) t0) ^ (fF D * N * N') := by
  have g1 := (GlobalTheory.T.inducedType_thetaGenusOne_permutes D).1
  obtain ⟨b, κ, hb, ⟨hκQ, hκ⟩, rfl⟩ := hG
  have hκ1 : ‖κ‖ = 1 := hκ (algebraMap Qbar ℂ)
  obtain ⟨L₁, L₁', h₁, h₁', hY⟩ := GlobalTheory.T.exists_selfDual_pair_galoisConjugate_homLattice D σ hσ N N' L L' hL hL'
  have hb' := GlobalTheory.T.orthonormalBasis_galois_map D σ hσ N N' _ b hb
  have eLa : La D (torTw D σ cc δ) L L' = La D (tor0 D cc δ) L₁ L₁' := by
    unfold La
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, A, hA, rfl⟩
      exact ⟨w, hw, A.map σ, (hY A).1 hA, rfl⟩
    · rintro ⟨w, hw, A, hA, rfl⟩
      have e : (A.map σ.symm).map σ = A := by ext i j; simp
      refine ⟨w, hw, A.map σ.symm, (hY _).2 (by rw [e]; exact hA), ?_⟩
      congr 1
      funext τ i j
      simp [embV, tor0, torTw]
  obtain ⟨hd, hinv⟩ := GlobalTheory.T.halfPeriodTheta_differentiable_and_signedTranslate_invariant D g1 cc δ hc t0 ht
  obtain ⟨o1, o2⟩ := GlobalTheory.T.orthonormal_realBasis_complex_coordinates D g1 cc δ N N' _ _ hb'
  have hth := GlobalTheory.T.orthonormalProductTheta_mem_thetaSpace D (tor0 D cc δ) N N' _ _ o1 _ hd hinv
  have hn := GlobalTheory.T.meanSquare_orthoProductTheta_eq_prod D (tor0 D cc δ) N N' _ _ (GlobalTheory.T.idealPeriodLattice_of_curveDatum D g1 cc δ hc).1 o1 o2 _ hd.continuous (by
    intro ω hω z
    obtain ⟨m, -, hm⟩ := hinv ω hω
    have := congrArg norm (hm z)
    rwa [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul] at this)
  have kB : KLat D (tor0 D cc δ) (LaB D (tor0 D cc δ) (fun j => (b j).map σ)) := Or.inl ⟨_, _, hb', rfl⟩
  have kL : KLat D (tor0 D cc δ) (La D (tor0 D cc δ) L₁ L₁') := Or.inr ⟨_, _, h₁, h₁', rfl⟩
  obtain ⟨-, u2, u3, -⟩ := GlobalTheory.ConjNorm.unitary_all D cc δ hc N N' _ _ kB kL _ hth
  have u4 := (GlobalTheory.ConjNorm.unitary_all D cc δ hc N N' _ _ kL kL _ u2).1
  unfold Th
  rw [eLa]
  set F := Iop D (tor0 D cc δ) (LaB D (tor0 D cc δ) (fun j => (b j).map σ)) (La D (tor0 D cc δ) L₁ L₁')
    (pullB D (tor0 D cc δ) (fun j => (b j).map σ) (GL3Theta.th0 (lamOf D cc δ) t0)) with hF
  change (fun z => κ * F z) ∈ ThSp D (tor0 D cc δ) (La D (tor0 D cc δ) L₁ L₁') ∧
    ∀ x, normSq D (tor0 D cc δ) (La D (tor0 D cc δ) L₁ L₁') (U D (tor0 D cc δ) x (fun z => κ * F z)) = _
  refine ⟨⟨u2.1.const_mul κ, fun x hx z => ?_⟩, fun x => ?_⟩
  · have := u2.2 x hx z
    simp only [U] at this ⊢
    linear_combination κ * this
  · refine Eq.trans ?_ hn
    rw [← u3, ← u4 x]
    unfold normSq
    simp only [U, norm_mul, hκ1, one_mul]
end GlobalTheory.ConjNorm

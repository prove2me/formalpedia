-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BranchNorm.normalModelOpenMappingCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:26.75704+00:00
-- url     : https://prove2.me/submissions/c0115b77-c1a0-4369-8c06-9eb98758562c

import Mathlib
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_CentredDiscCoverCurveHolds
import Definitions.hex_76.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_IsolatedPointsCountPrime
import Definitions.hex_94.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_InjectiveHolomorphicJacobianNeZeroHolds
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_ParametrisationSheetsConnectedHolds
import Definitions.hex_3a.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_BranchInverseOffHypersurfaceHolds
import Definitions.hex_db.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_RegularLocusIdentityHolds
import Definitions.hex_51.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchNormalisation
import Definitions.hex_23.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchPlace
import Definitions.hex_82.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchInComponent
import Definitions.hex_04.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPrimeBranchDimOne
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Definitions.hex_59.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalCurveBranchOrder
import Definitions.hex_fe.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalCurvePointDVR
import Definitions.hex_3a.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMinimalPrimePlace
import Definitions.hex_fb.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaceHasBranch
import Definitions.hex_3a.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaceBranchExists
import Definitions.hex_ab.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPrimePlaceBranchExists
import Definitions.hex_36.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPointOfPlace
import Definitions.hex_e4.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalisationModelLocalization
import Definitions.hex_e6.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PModelLocalizationMaximalPoint
import Definitions.hex_37.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLocalizationAtPrimeQuotient
import Definitions.hex_9d.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelProjectionLocallyInjective
import Definitions.hex_a7.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPuncturedBranchInOneBranch
import Definitions.hex_c7.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchImageNhdOffCentre
import Definitions.hex_79.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPuncturedBranchSameOrder
import Definitions.hex_2e.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveResidueDegree
import Definitions.hex_cb.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_POrdFiniteNonZeroDivisor
import Definitions.hex_84.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelExists
import Definitions.hex_b8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSameOrderBranchesMeet
import Definitions.hex_2d.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPrimeBranchPlace
import Definitions.hex_ce.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchLift
import Definitions.hex_06.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveCoordinateGraph
import Definitions.hex_e3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPuncturedCurveDiscInverse
import Definitions.hex_94.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicDerivNeZero
import Definitions.hex_ca.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalCurveRegularPoint
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_a4.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelProper
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_76.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchIntDecompose
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_19.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranches
import Definitions.hex_a3.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveBranchLength
import Definitions.hex_37.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegBallMass
import Definitions.hex_ea.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegLelongMono
import Definitions.hex_88.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSmallSetBallCover
import Definitions.hex_f4.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BranchNormalisationHolds
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_a0.hex_18.Thm_P2M_GroundTheory_Heights__Heights_AutoClose_IsolatedPointsCountPrime_504427ae67f1
import Theorems.hex_e8.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AutoClose_NormalCurveRegularPoint_7cc8dcc73fa9
import Theorems.hex_e3.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_AutoClose_injective_holomorphic_open_holds_c60d02fdbfe8
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_fd.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
import Theorems.hex_30.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
import Theorems.hex_d4.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_TorsionForm_mono_2be092ed6a73
import Theorems.hex_54.hex_38.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModel_ringKrullDim_eq_f992c3ae4c72
import Theorems.hex_70.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_Inter_PluckerRelations_key_71b309e14059
import Theorems.hex_d4.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_DimTie_ringKrullDim_eq_62996ccb0278
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BranchNorm
open MvPolynomial Filter Topology GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ComplexSets
noncomputable section
namespace GlobalTheory.CompanionTheory.BranchNorm
theorem _root_.solution (n : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (U : Set (Fin 1 → ℂ)) (φ : (Fin 1 → ℂ) → Fin n ⊕ Fin M.m → ℂ)
    (_hJ : J.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = (1 : ℕ))
    (hU : IsOpen U) (hφd : DifferentiableOn ℂ φ U) (hφi : Set.InjOn φ U)
    (hφZ : Set.MapsTo φ U (IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal)) :
    ∃ O : Set (Fin n ⊕ Fin M.m → ℂ), IsOpen O ∧ φ '' U = IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal ∩ O := by
  have hdim' : ringKrullDim (MvPolynomial (Fin n ⊕ Fin M.m) ℂ ⧸ M.ideal) = (1 : ℕ) := by
    rw [M.ringKrullDim_eq, hdim]
  have key : ∀ τ ∈ U, ∃ W : Set (Fin n ⊕ Fin M.m → ℂ), IsOpen W ∧ φ τ ∈ W ∧
      IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal ∩ W ⊆ φ '' U := by
    intro τ hτ
    obtain ⟨A, O, V, g, hO, hV, hwV, hg, hAg, hZV⟩ :=
      GroundTheory.Heights₂.Heights.AutoClose.NormalCurveRegularPoint (Fin n ⊕ Fin M.m) M.ideal (φ τ) M.isPrime
        M.isIntegrallyClosed hdim' (hφZ hτ)
    set D : Set (Fin 1 → ℂ) := U ∩ φ ⁻¹' V with hD
    have hDo : IsOpen D := hφd.continuousOn.isOpen_inter_preimage hU hV
    have hφg : ∀ σ ∈ D, ∃ y ∈ O, g y = φ σ := fun σ hσ ↦ by
      have : φ σ ∈ g '' O := hZV ▸ ⟨hφZ hσ.1, hσ.2⟩
      exact this
    have hgA : ∀ σ ∈ D, g (A (φ σ)) = φ σ := fun σ hσ ↦ by
      obtain ⟨y, hy, hyφ⟩ := hφg σ hσ
      rw [← hyφ, hAg y hy]
    have hhd : DifferentiableOn ℂ (fun σ ↦ A (φ σ)) D :=
      A.differentiable.comp_differentiableOn (hφd.mono Set.inter_subset_left)
    have hhi : Set.InjOn (fun σ ↦ A (φ σ)) D := fun s hs t ht h ↦
      hφi hs.1 ht.1 (by rw [← hgA s hs, ← hgA t ht]; exact congrArg g h)
    have hopen : IsOpen ((fun σ ↦ A (φ σ)) '' D) :=
      GroundTheory.Heights₂.Heights.AutoClose.injective_holomorphic_open_holds 1 D _ hDo hhd hhi
    refine ⟨V ∩ A ⁻¹' ((fun σ ↦ A (φ σ)) '' D), hV.inter (hopen.preimage A.continuous),
      ⟨hwV, τ, ⟨hτ, hwV⟩, rfl⟩, ?_⟩
    rintro z ⟨hzZ, hzV, σ, hσ, hσz⟩
    obtain ⟨y, hy, rfl⟩ : z ∈ g '' O := hZV ▸ ⟨hzZ, hzV⟩
    refine ⟨σ, hσ.1, ?_⟩
    rw [← hgA σ hσ]
    have : A (φ σ) = y := hσz.trans (hAg y hy)
    rw [this]
  choose! W hWo hWm hWs using key
  refine ⟨⋃ τ ∈ U, W τ, isOpen_biUnion fun τ hτ ↦ hWo τ hτ, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨hφZ hτ, Set.mem_biUnion hτ (hWm τ hτ)⟩
  · rintro z ⟨hzZ, hz⟩
    obtain ⟨τ, hτ, hzW⟩ := Set.mem_iUnion₂.1 hz
    exact hWs τ hτ ⟨hzZ, hzW⟩
end GlobalTheory.CompanionTheory.BranchNorm

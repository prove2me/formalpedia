-- Prove2me | solution 1 for GlobalTheory.CMSharedCompare.Partner.eigLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:15:42.719323+00:00
-- url     : https://prove2.me/submissions/5f769501-ae99-4d4e-84fb-e507435d0ee6

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_92.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFibres
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermitianMetricDifferentialEqOfPairingRelation
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPoints
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsAbelianSchemeOfIsPrincipal
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_CMSharedCompare_isVec_unique
import Theorems.hex_f5.hex_c9.Thm_GlobalTheory_CMSharedCompare_mem_eigenSp_iff
import Theorems.hex_58.hex_c0.Thm_GlobalTheory_CMSharedCompare_Partner_isCoord_iff
import Theorems.hex_c4.hex_7c.Thm_GlobalTheory_CMSharedCompare_Partner_isCoord_of_isVec
import Theorems.hex_52.hex_63.Thm_GlobalTheory_CMSharedCompare_Partner_lieLat_eq
import Theorems.hex_fc.hex_6b.Thm_GlobalTheory_CM_IntCoord_isLieComb_one_iff
import Theorems.hex_ab.hex_6e.Thm_GlobalTheory_CM_integral_tangent_coordinates
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke
noncomputable section
open GlobalTheory GlobalTheory.CMSharedCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
variable {T T' : PAT H (Sp (𝓞 K))}
open GlobalTheory.CMSharedCompare.Partner
variable {F : GenFib T.pol} {F' : GenFib T'.pol} (Q : Partner F) (Q' : Partner F')
namespace GlobalTheory.CMSharedCompare.Partner
theorem _root_.solution (τ : 𝓞 E →+* 𝓞 K) (τ' : E →+* K) (hτ : ∀ a : 𝓞 E, τ' (a : E) = (τ a : K)) :
    F.eigLat T.t.act τ = Q.fib.eigenLat τ' := by
  obtain ⟨-, h₂, -, h₄, h₅, h₆⟩ := integral_tangent_coordinates K _ F
  ext c
  rw [h₆, EigenLatticeFibres.GenFib.eigenLat, Submodule.mem_inf, ← Q.lieLat_eq, h₅, Submodule.restrictScalars_mem,
    mem_eigenSp_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨⟨u, hu⟩, fun a x hx => ?_⟩
    have := ((Q.isCoord_iff _ _).1 (h₄ _ _ _ _ hu (he a))).2
    rw [isVec_unique Q.fib hx ((Q.isCoord_iff _ _).1 hu).2, hτ, Category.assoc]
    exact this
  · rintro ⟨⟨u, hu⟩, he⟩
    refine ⟨u, hu, fun a => ?_⟩
    have h := he a _ ((Q.isCoord_iff _ _).1 hu).2
    rw [hτ, Category.assoc] at h
    have h' := (IntCoord.isLieComb_one_iff (τ a) u _).2 rfl
    rw [h₂ _ _ _ (Q.isCoord_of_isVec (u := u ≫ T.t.act.act a) h) (h₄ _ _ _ _ hu h')]
    exact h'
end GlobalTheory.CMSharedCompare.Partner

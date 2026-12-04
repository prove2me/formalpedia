-- Prove2me | solution 1 for GlobalTheory.CMClaims.card_torsion_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:46.785663+00:00
-- url     : https://prove2.me/submissions/56a8e98b-1c98-4a4d-b59e-bfd8c57a73ca

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamObj
import Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_CMObjBundlePull
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMulEquivPointsOfIsGrpPullback
import Definitions.hex_82.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingActIffOAct
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingHomExtRingOfIntegers
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
import Definitions.hex_97.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_BarEqOfLamEqMultiplier
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDvrModelLieBasisAtPrime
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommonDenominatorOfValuationLeOne
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_24.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtDvrAndLaws
import Definitions.hex_e8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DimEqOfFiniteSurjective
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi Formalism.L2.LamCM Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding IsTan
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke.CMObjBundlePull
open GlobalTheory GlobalTheory.CMClaims
namespace GlobalTheory.CMClaims
theorem _root_.solution {M N : Type} [CommGroup M] [CommGroup N] (F : M →* N) (hF : Function.Surjective F) (m : ℕ)
    (hm : ∀ x, F x = 1 → x ^ (m + 1) = 1) :
    Nat.card {x : M // x ^ (m + 2) = 1} = Nat.card {y : N // y ^ (m + 2) = 1} := by
  refine Nat.card_eq_of_bijective (fun x => ⟨F x.1, by rw [← map_pow, x.2, map_one]⟩) ⟨fun a b e => ?_, fun y => ?_⟩
  · have e₁ : F (a.1 / b.1) = 1 := by rw [map_div, div_eq_one]; exact congrArg Subtype.val e
    have e₂ : (a.1 / b.1) ^ (m + 2) = 1 := by rw [div_pow, a.2, b.2, div_one]
    rw [pow_succ, hm _ e₁, _root_.one_mul, div_eq_one] at e₂
    exact Subtype.ext e₂
  · obtain ⟨x, hx⟩ := hF y.1
    have e₁ : (x ^ (m + 2)) ^ (m + 1) = 1 := hm _ (by rw [map_pow, hx, y.2])
    refine ⟨⟨x ^ ((m + 1) * (m + 1)), ?_⟩, Subtype.ext ?_⟩
    · rw [← pow_mul, show (m + 1) * (m + 1) * (m + 2) = (m + 2) * (m + 1) * (m + 1) by ring, pow_mul, pow_mul, e₁, one_pow]
    · change F _ = y.1
      rw [map_pow, hx, show (m + 1) * (m + 1) = (m + 2) * m + 1 by ring, pow_succ, pow_mul, y.2, one_pow, _root_.one_mul]
end GlobalTheory.CMClaims

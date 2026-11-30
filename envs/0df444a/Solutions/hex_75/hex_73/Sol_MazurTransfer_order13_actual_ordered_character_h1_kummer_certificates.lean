-- Prove2me | solution 1 for MazurTransfer.order13_actual_ordered_character_h1_kummer_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-19T01:10:39.265514+00:00
-- url     : https://prove2.me/submissions/f5ba1037-ba64-4281-8176-d5c67bf85c48

/-
Copyright (c) 2026 Vas and contributors. Released under Apache-2.0.
Design boundary: choose each actual exact-sequence witness coherently for
its coefficient and continuous H1 maps. The labeled character sequences
are exact at the original norm-kernel H1 globally and on every subgroup.
Named downstream consumer: actual norm-character Kummer kernel control.
-/
import Mathlib
import Definitions.hex_87.hex_17.Def_MazurTransfer_Order13ActualNormKernelReflectionOriginalRestrictedCompleteEquivalencesAndEmbeddingCertificatesExplicitFiniteExponentContextV220261018
import Definitions.hex_29.hex_e4.Def_MazurTransfer_Order13CyclotomicReflectionParameterOriginalPolynomialDataAndConstructorCertificates20261018
import Definitions.hex_5f.hex_f3.Def_MazurTransfer_Order13ActualCoefficientFunctionFieldActionAndReflectionParameterOriginalDataMinimalPublicNamespacesV220261018
import Definitions.hex_f0.hex_e1.Def_MazurTransfer_Order13ActualNormKernelRanksTwoOriginalModuleContextData20261018
import Definitions.hex_f9.hex_d3.Def_MazurTransfer_Order13ActualNormKernelCyclotomicQuotientOriginalPredicateData20261018
import Definitions.hex_36.hex_4e.Def_MazurTransfer_Order13ActualThirteenthCyclotomicReflectedCharacterOriginalData20261018
import Definitions.hex_8f.hex_5d.Def_MazurTransfer_Order13ActualArithmeticCharacterExactSequenceOriginalPredicateDataExplicitFiniteModuleNamespaceV220261018
import Definitions.hex_d4.hex_ca.Def_MazurTransfer_Order13ActualNormKernelCyclotomicCharacterIntertwiningOriginalData20261018
import Definitions.hex_3e.hex_e3.Def_MazurTransfer_Order13ActualComplementaryCharacterExactSequenceOriginalFixedVectorAndPredicateData20261018
import Definitions.hex_d6.hex_a9.Def_MazurTransfer_Order13ActualNormKernelEigenCharacterIntertwiningOriginalDataAndEquivarianceCertificate20261018
import Definitions.hex_05.hex_6a.Def_MazurTransfer_Order13ActualNormCharacterH1ExactSequenceData
import Definitions.hex_f3.hex_05.Def_MazurTransfer_Order13ActualNormCharacterKummerKernelControlData
import Theorems.hex_ad.hex_73.Thm_MazurTransfer_order13_actual_ordered_arithmetic_character_sequence_certificates
import Theorems.hex_aa.hex_0a.Thm_MazurTransfer_Order13ActualNormCharacterH1Exactness_hasExactCharacterH1Sequence_of_intertwiners
import Theorems.hex_05.hex_f6.Thm_MazurTransfer_Order13ActualNormCharacterKummerKernelControl_hasExactCharacterKummerSequence_of_intertwiners
import Theorems.hex_de.hex_89.Thm_MazurTransfer_Order13ActualPicardGeometricNormPreimages_schemePi_geometricPoint_surjective
import Theorems.hex_41.hex_17.Thm_MazurTransfer_Order13ActualPicardGeometricNormPreimages_schemePiConjugate_geometricPoint_surjective
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicCurve MazurTransfer
open NeronModelInfra GoodReductionJacobian
open Order13ActualPicardDiamondSchemeEndomorphism Order13ActualPicardNormKernelGaloisAction
open Order13ActualNormKernelCyclotomicCharacter Order13ActualNormKernelCyclotomicQuotient
open Order13ActualNormKernelF19Representation NineteenRootsGaloisRepresentation
open Order13ActualNineteenTorsionNormPairingAdjoint Order13ActualNormKernelProductCardinality
open Order13ActualNormKernelNineteenEmbedding
open scoped CategoryTheory.MonObj
attribute [local instance] kernelCharacterOriginalGroupProvider20261018 kernelCharacterOriginalCommProvider20261018 kernelCharacterOriginalPiHomProvider20261018 kernelCharacterOriginalConjugateHomProvider20261018 kernelCharacterOriginalPrimeProvider20261018 kernelCharacterOriginalLeftModuleProvider20261018 kernelCharacterOriginalRightModuleProvider20261018 kernelCharacterOriginalRootsModuleProvider20261018 kernelNineteenEmbeddingOriginalFiniteProvider20261018

open MazurTorsion.XOneThirteenProjectiveCurve
open Order13ActualNormKernelRanksTwo
open Order13ActualPicardSchemeNineteenNorm
attribute [local instance] originalNormKernelRanksTwoPiFiniteProvider20261018 originalNormKernelRanksTwoConjugateFiniteProvider20261018 originalNormKernelRanksTwoPiExponentProvider20261018 originalNormKernelRanksTwoConjugateExponentProvider20261018 originalNormKernelRanksTwoPiModuleProvider20261018 originalNormKernelRanksTwoConjugateModuleProvider20261018

local instance sourceOrderedH1KummerRationalFactProvider20261019 : Fact ((104 : ℚ) ≠ 0) := ⟨by norm_num⟩

open Order13ReflectionParameter Order13ActualNormKernelReflection
open Order13ActualReflectionPairingOrthogonality Order13ActualGeometricNineteenDivisorialPairing
open Order13ReflectionSexticSymmetry Order13ActualReflectionCoefficientCovariance Order13CyclotomicReflectionCoefficients
open Order13ActualNineteenTorsionReflection Order13ActualGeometricNineteenTorsionDiamondComparison
open MazurTransfer.ThirteenToNineteenCharacters MazurTransfer.Order13ActualCyclotomicThirteenKernelCharacter
attribute [local instance] characterOriginalPrime13Provider20261018 characterOriginalPrime19Provider20261018
open MazurTransfer.Order13ActualArithmeticCharacterExactSequence MazurTransfer.ScalarCharacterLine
open Order13ActualComplementaryCharacterExactSequence Order13ActualNormKernelEigenCharacterQuotient RepresentationCharacterTwist
open Order13ActualNormKernelCrossPairing
open Order13ActualNormKernelInvariantDimensions
open Order13ActualNormCharacterH1Exactness Order13ActualNormCharacterKummerKernelControl
open RepresentationCharacterTwist ScalarCharacterLine Order13ActualPicardGeometricNormPreimages
namespace MazurTransfer.ActualOrderedH1KummerProofHelpers20261019
variable (K : Type) [Field K] [CharZero K] [IsGalois ℚ K] [IsAlgClosed K]
theorem actual_ordered_character_h1_exact_sequences
    (z : K) (hz : IsPrimitiveRoot z 13) (𝒱 : (curveScheme ℚ).TwoAffineOpenCover) :
    HasExactCharacterH1Sequence K schemePi
      (scalarRepresentation (piConjugateReflectedCharacter K z hz)) (rootsRepresentation K) ∧
    HasExactCharacterH1Sequence K schemePiConjugate
      (Representation.trivial (ZMod 19) (K ≃ₐ[ℚ] K) (ZMod 19))
      (twist (piConjugateReflectedCharacter K z hz)⁻¹ (rootsRepresentation K)) := by
  obtain ⟨hpi, hbar⟩ := (MazurTransfer.order13_actual_ordered_arithmetic_character_sequence_certificates).1 K z hz 𝒱
  obtain ⟨i, p, hi, hp, hk⟩ := hpi
  obtain ⟨j, q, hj, hq, hjk⟩ := hbar
  exact ⟨hasExactCharacterH1Sequence_of_intertwiners K schemePi _ _ i p hi hp hk,
    hasExactCharacterH1Sequence_of_intertwiners K schemePiConjugate _ _ j q hj hq hjk⟩


theorem actual_ordered_character_kummer_kernel_control
    (z : K) (hz : IsPrimitiveRoot z 13) (𝒱 : (curveScheme ℚ).TwoAffineOpenCover) :
    HasExactCharacterKummerSequence K schemePi
      (scalarRepresentation (piConjugateReflectedCharacter K z hz)) (rootsRepresentation K)
      (schemePi_geometricPoint_surjective K) ∧
    HasExactCharacterKummerSequence K schemePiConjugate
      (Representation.trivial (ZMod 19) (K ≃ₐ[ℚ] K) (ZMod 19))
      (twist (piConjugateReflectedCharacter K z hz)⁻¹ (rootsRepresentation K))
      (schemePiConjugate_geometricPoint_surjective K) := by
  obtain ⟨hpi, hbar⟩ := (MazurTransfer.order13_actual_ordered_arithmetic_character_sequence_certificates).1 K z hz 𝒱
  obtain ⟨i, p, hi, hp, hk⟩ := hpi
  obtain ⟨j, q, hj, hq, hjk⟩ := hbar
  exact ⟨hasExactCharacterKummerSequence_of_intertwiners K schemePi _ _ i p
      (schemePi_geometricPoint_surjective K) hi hp hk,
    hasExactCharacterKummerSequence_of_intertwiners K schemePiConjugate _ _ j q
      (schemePiConjugate_geometricPoint_surjective K) hj hq hjk⟩

end MazurTransfer.ActualOrderedH1KummerProofHelpers20261019
theorem solution :
    (∀ (K : Type) [Field K] [CharZero K] [IsGalois ℚ K] [IsAlgClosed K]
    (z : K) (hz : IsPrimitiveRoot z 13) (𝒱 : (curveScheme ℚ).TwoAffineOpenCover) ,
    HasExactCharacterH1Sequence K schemePi
      (scalarRepresentation (piConjugateReflectedCharacter K z hz)) (rootsRepresentation K) ∧
    HasExactCharacterH1Sequence K schemePiConjugate
      (Representation.trivial (ZMod 19) (K ≃ₐ[ℚ] K) (ZMod 19))
      (twist (piConjugateReflectedCharacter K z hz)⁻¹ (rootsRepresentation K))) ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsGalois ℚ K] [IsAlgClosed K]
    (z : K) (hz : IsPrimitiveRoot z 13) (𝒱 : (curveScheme ℚ).TwoAffineOpenCover) ,
    HasExactCharacterKummerSequence K schemePi
      (scalarRepresentation (piConjugateReflectedCharacter K z hz)) (rootsRepresentation K)
      (schemePi_geometricPoint_surjective K) ∧
    HasExactCharacterKummerSequence K schemePiConjugate
      (Representation.trivial (ZMod 19) (K ≃ₐ[ℚ] K) (ZMod 19))
      (twist (piConjugateReflectedCharacter K z hz)⁻¹ (rootsRepresentation K))
      (schemePiConjugate_geometricPoint_surjective K)) := by
  exact ⟨MazurTransfer.ActualOrderedH1KummerProofHelpers20261019.actual_ordered_character_h1_exact_sequences, MazurTransfer.ActualOrderedH1KummerProofHelpers20261019.actual_ordered_character_kummer_kernel_control⟩
#print axioms solution

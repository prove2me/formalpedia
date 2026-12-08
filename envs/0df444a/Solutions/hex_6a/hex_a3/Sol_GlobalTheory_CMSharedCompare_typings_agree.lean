-- Prove2me | solution 1 for GlobalTheory.CMSharedCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:03:15.007562+00:00
-- url     : https://prove2.me/submissions/19263d31-6518-4fa0-a453-38de9eaae56d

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
import Theorems.hex_a0.hex_60.Thm_GlobalTheory_CMSharedCompare_nonempty_partner
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_CMSharedCompare_exists_partner
import Theorems.hex_58.hex_c0.Thm_GlobalTheory_CMSharedCompare_Partner_isCoord_iff
import Theorems.hex_52.hex_63.Thm_GlobalTheory_CMSharedCompare_Partner_lieLat_eq
import Theorems.hex_a6.hex_3e.Thm_GlobalTheory_CMSharedCompare_Partner_isDiffOf_iff
import Theorems.hex_ba.hex_57.Thm_GlobalTheory_CMSharedCompare_Partner_eigLat_eq
import Theorems.hex_12.hex_0f.Thm_GlobalTheory_CMSharedCompare_Partner_isHerm_iff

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
namespace GlobalTheory.CMSharedCompare
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K]
    [NumberField K] :
    (∀ T : PAT H (Sp (𝓞 K)),
      (∀ F : GenFib T.pol, Nonempty (Partner F)) ∧
      (∀ G : EigenLatticeFibres.GenFib T.t, ∃ (F : GenFib T.pol) (Q : Partner F), Q.fib = G) ∧
      ∀ (F : GenFib T.pol) (Q : Partner F),
        (∀ u c, F.IsCoord u c ↔
          IsTangent u ∧ Q.fib.IsVec c (spMap (Chart.dualMapR (algebraMap (𝓞 K) K)) ≫ u.left)) ∧
        F.lieLat = Q.fib.lieLat ∧
        (∀ τ : E →+* K, F.eigLat T.t.act (RingOfIntegers.mapRingHom τ) = Q.fib.eigenLat τ) ∧
        (∀ h, F.IsHerm h ↔ Q.fib.IsPiH h) ∧
        ∀ (T' : PAT H (Sp (𝓞 K))) (F' : GenFib T'.pol) (Q' : Partner F') (f : T.t.G ⟶ T'.t.G) M,
          F.IsDiffOf F' f M ↔ Q.fib.IsDiff Q'.fib f M) ∧
    (∀ t : SAB H (Sp (𝓞 K)), CMCurveHermitianForms.IsPrincipal t ↔ ∃ T : PAT H (Sp (𝓞 K)), T.t = t) ∧
    Function.Bijective (RingOfIntegers.mapRingHom : (E →+* K) → (𝓞 E →+* 𝓞 K)) ∧
    (Splits E K ↔ EigenLatticeFibres.SplitsE E K) ∧
    ∀ (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p q : ℕ),
      ∃ e : CMObj H K ρ σ₁ p q ≃ {_Y : EigenLatticeFibres.CMObj H K ρ p q // EigenLatticeFibres.SplitsE E K}, ∀ X,
        (e X).1.A = (X.A true).t ∧ (e X).1.A' = (X.A false).t ∧ (e X).1.B = X.B.t ∧
        (∀ i, HEq ((e X).1.ph i) (X.φ (Sum.inl i)) ∧ (e X).1.h i = X.hh (Sum.inl i)) ∧
        ∀ j, HEq ((e X).1.ph' j) (X.φ (Sum.inr j)) ∧ (e X).1.h' j = X.hh (Sum.inr j) :=
  ⟨fun _ => ⟨nonempty_partner, exists_partner, fun _ Q => ⟨Q.isCoord_iff, Q.lieLat_eq,
      fun τ => Q.eigLat_eq _ τ fun _ => rfl, Q.isHerm_iff, fun _ _ Q' => Q.isDiffOf_iff Q'⟩⟩,
    fun t => ⟨fun h => ⟨patOf t h, rfl⟩, fun ⟨T, h⟩ => h ▸ isPrincipal T⟩,
    mapRingHom_bijective E K, splits_iff E K, fun ρ σ₁ p q => ⟨cmObjEquiv H K ρ σ₁ p q, fun _ =>
      ⟨rfl, rfl, rfl, fun _ => ⟨HEq.rfl, rfl⟩, fun _ => ⟨HEq.rfl, rfl⟩⟩⟩⟩
end GlobalTheory.CMSharedCompare

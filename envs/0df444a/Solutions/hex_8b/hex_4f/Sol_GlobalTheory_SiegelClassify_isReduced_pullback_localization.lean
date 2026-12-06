-- Prove2me | solution 1 for GlobalTheory.SiegelClassify.isReduced_pullback_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:16.590718+00:00
-- url     : https://prove2.me/submissions/edc5f626-ee4c-49dc-8ca1-9bfaef0dd0b5

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChangeStatement
import Definitions.hex_c8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancelStatement
import Definitions.hex_87.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExtStatement
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelStatement
import Definitions.hex_34.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChangeStatement
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClassifyingFiniteUnramified
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelClassify
namespace GlobalTheory.SiegelClassify
theorem _root_.solution {o O : Type} [CommRing o] [CommRing O] [Algebra o O] (M : Submonoid o)
    [IsLocalization M O] {X : Scheme.{0}} (s : X ⟶ Sp o) [IsReduced X] :
    IsReduced (pullback s (spMap (algebraMap o O))) := by
  have h1 : IsPreimmersion (spMap (algebraMap o O)) := IsPreimmersion.of_isLocalization M
  have h2 : Flat (spMap (algebraMap o O)) := by
    rw [spMap, HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat O M)
  let π := pullback.fst s (spMap (algebraMap o O))
  have h3 : IsPreimmersion π := inferInstance
  have h4 : Flat π := inferInstance
  have : ∀ x, _root_.IsReduced ((pullback s (spMap (algebraMap o O))).presheaf.stalk x) := fun x => by
    have hs : Function.Surjective (π.stalkMap x) := π.stalkMap_surjective x
    have hf := Flat.stalkMap π x
    have hi : Function.Injective (π.stalkMap x) := by
      algebraize [(π.stalkMap x).hom]
      have : IsLocalHom (algebraMap (X.presheaf.stalk (π x)) ((pullback s (spMap (algebraMap o O))).presheaf.stalk x)) :=
        inferInstanceAs (IsLocalHom (π.stalkMap x).hom)
      have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := X.presheaf.stalk (π x))
        (B := (pullback s (spMap (algebraMap o O))).presheaf.stalk x)
      exact FaithfulSMul.algebraMap_injective (X.presheaf.stalk (π x)) _
    exact isReduced_of_injective (RingEquiv.ofBijective (π.stalkMap x).hom ⟨hi, hs⟩).symm (RingEquiv.injective _)
  exact isReduced_of_isReduced_stalk _
end GlobalTheory.SiegelClassify

-- Prove2me | solution 2 for GlobalTheory.SiegelClassify.dense_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:12.276228+00:00
-- url     : https://prove2.me/submissions/1e6b3667-3e1a-4d96-b229-c29b3c8a550e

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
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
theorem _root_.solution {B O : Type} [CommRing B] [CommRing O] [IsDomain O] (z : B →+* O) (hz : Function.Injective z)
    {T : Scheme.{0}} (sT : T ⟶ Sp O) [Flat sT] : Dense {x : T | ((sT ≫ spMap z) x).asIdeal = ⊥} := by
  intro x
  have hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O) ⤳ sT x :=
    (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨x', hx', e⟩ := Flat.generalizingMap sT hη
  refine closure_mono (Set.singleton_subset_iff.2 ?_) hx'.mem_closure
  change ((sT ≫ spMap z) x').asIdeal = ⊥
  rw [Scheme.Hom.comp_apply, e]
  change Ideal.comap z ⊥ = ⊥
  exact Ideal.comap_bot_of_injective z hz
end GlobalTheory.SiegelClassify

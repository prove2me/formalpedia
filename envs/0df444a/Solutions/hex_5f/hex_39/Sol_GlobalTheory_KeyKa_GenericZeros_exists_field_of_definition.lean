-- Prove2me | solution 1 for GlobalTheory.KeyKa.GenericZeros.exists_field_of_definition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:05:02.456873+00:00
-- url     : https://prove2.me/submissions/d7783848-2772-4ae7-addf-3ed39d282505

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfGenericLinearFormsVanish
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FiniteOfIsClosedSingleton
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Theorems.hex_2a.hex_22.Thm_GlobalTheory_KeyKa_GenericZeros_trdeg_adjoin_range_le
import Theorems.hex_0f.hex_fc.Thm_GlobalTheory_KeyKa_GenericZeros_spMap_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_65.hex_41.Thm_GlobalTheory_trdeg_eq_of_smoothOfRelativeDimension
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.GenericZeros
open EtBaseChange
namespace GlobalTheory.KeyKa.GenericZeros
theorem _root_.solution {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Sp k) (g : ℕ) (hf : SmoothOfRelativeDimension g f) (p : Sp K ⟶ X)
    (hp : p ≫ f = spMap (algebraMap k K)) :
    ∃ F : IntermediateField k K, Algebra.trdeg k F ≤ g ∧ ∃ q : Sp F ⟶ X,
      q ≫ f = spMap (algebraMap k F) ∧ spMap (algebraMap F K) ≫ q = p := by
  obtain ⟨R, j, hj, hmem, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := p (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  have hr : Set.range p ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    obtain rfl : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    exact hmem
  let ψ₀ : R ⟶ CommRingCat.of K := Spec.preimage (IsOpenImmersion.lift j p hr)
  have h₀ : Spec.map ψ₀ ≫ j = p := by
    rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _
  let a : CommRingCat.of k ⟶ R := Spec.preimage (j ≫ f)
  have ha : j ≫ f = Spec.map a := (Spec.map_preimage _).symm
  let _ : Algebra k R := a.hom.toAlgebra
  have hc : a ≫ ψ₀ = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← ha, ← Category.assoc, h₀, hp]
  let ψ : R →ₐ[k] K := { ψ₀.hom with commutes' := fun r => congrArg (fun q => q.hom r) hc }
  have : Nontrivial R := ψ₀.hom.domain_nontrivial
  have htr : Algebra.trdeg k R = g := trdeg_eq_of_smoothOfRelativeDimension k X f g hf R j hj ha
  let F := IntermediateField.adjoin k (Set.range ψ)
  let ψ' : R →+* F := ψ₀.hom.codRestrict F fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  refine ⟨F, htr ▸ trdeg_adjoin_range_le ψ, spMap ψ' ≫ j, ?_, ?_⟩
  · have e : ψ'.comp a.hom = algebraMap k F := RingHom.ext fun r => Subtype.ext (ψ.commutes r)
    rw [Category.assoc, ← e, ← spMap_comp]
    exact congrArg (spMap ψ' ≫ ·) ha
  · rw [← Category.assoc, spMap_comp]
    exact h₀
end GlobalTheory.KeyKa.GenericZeros

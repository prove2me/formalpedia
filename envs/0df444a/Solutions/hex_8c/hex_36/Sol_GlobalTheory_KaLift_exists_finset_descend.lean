-- Prove2me | solution 1 for GlobalTheory.KaLift.exists_finset_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:09:52.486841+00:00
-- url     : https://prove2.me/submissions/6226b7ed-7959-4dd0-9058-0a2d703a9f01

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_95.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCompleteDiscreteValuationRingWithResidues
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TransversalZerosLiftOfIsAdicCompleteStatement
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsInvariantOfSplitZerosTorsionStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_KaLift_epi_spMap
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_28.hex_8d.Thm_GlobalTheory_TorsionUnique_HasDeg_mul
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.KaLift
namespace GlobalTheory.KaLift
theorem _root_.solution {O Ω : Type} [CommRing O] [Field Ω] {X : Scheme.{0}} (p : X ⟶ Sp O)
    [LocallyOfFiniteType p] (r : O →+* Ω) (q : Sp Ω ⟶ X) (hq : q ≫ p = spMap r) :
    ∃ S : Finset Ω, ∀ (k : Type) [Field k] (σ : k →+* Ω) (t : O →+* k), σ.comp t = r → (∀ a ∈ S, a ∈ Set.range σ) →
      ∃ q' : Sp k ⟶ X, spMap σ ≫ q' = q ∧ q' ≫ p = spMap t := by
  classical
  obtain ⟨_, ⟨U, hU', rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (q (IsLocalRing.closedPoint Ω))) isOpen_univ
  have hU : IsAffineOpen U := hU'
  have hr : Set.range q ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨z, rfl⟩
    rw [hU.range_fromSpec, Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
    exact hx
  obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec q hr)
  have hgq : Spec.map g ≫ hU.fromSpec = q := by rw [hg, IsOpenImmersion.lift_fac]
  obtain ⟨c, hc⟩ := Spec.map_surjective (hU.fromSpec ≫ p)
  have hft : c.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hc]
    infer_instance
  have hcg : g.hom.comp c.hom = r := by
    have : Spec.map (c ≫ g) = Spec.map (CommRingCat.ofHom r) := by
      rw [Spec.map_comp, hc, ← Category.assoc, hgq, hq]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  letI := c.hom.toAlgebra
  obtain ⟨s, hs⟩ := hft.out
  refine ⟨s.image g.hom, fun k _ σ t ht hS => ?_⟩
  have hmem : ∀ b, g.hom b ∈ σ.range := fun b => by
    have hb : b ∈ Algebra.adjoin _ (s : Set Γ(X, U)) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact hS _ (Finset.mem_image_of_mem _ hb)
    | algebraMap a => exact ⟨t a, (RingHom.congr_fun ht a).trans (RingHom.congr_fun hcg a).symm⟩
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let e : k ≃+* σ.range := RingEquiv.ofBijective σ.rangeRestrict
    ⟨fun a b h => σ.injective (congrArg Subtype.val h), σ.rangeRestrict_surjective⟩
  let g' : Γ(X, U) →+* k := e.symm.toRingHom.comp (g.hom.codRestrict σ.range hmem)
  have hg' : σ.comp g' = g.hom := RingHom.ext fun b => congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem b⟩)
  have h₁ : spMap σ ≫ spMap g' ≫ hU.fromSpec = q := by
    rw [← Category.assoc, ← spMap_comp, hg']
    exact hgq
  refine ⟨spMap g' ≫ hU.fromSpec, h₁, ?_⟩
  haveI := epi_spMap σ
  rw [← cancel_epi (spMap σ), ← Category.assoc, h₁, hq, ← spMap_comp, ht]
end GlobalTheory.KaLift

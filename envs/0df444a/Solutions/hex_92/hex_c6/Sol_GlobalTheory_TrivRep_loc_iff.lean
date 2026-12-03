-- Prove2me | solution 1 for GlobalTheory.TrivRep.loc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:33.758999+00:00
-- url     : https://prove2.me/submissions/d5d8d4ab-c562-48c0-a98a-254c52779fe6

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Theorems.hex_20.hex_99.Thm_GlobalTheory_AbLaw_CubeOpen_triv_comp
import Theorems.hex_11.hex_aa.Thm_GlobalTheory_AbLaw_CubeOpen_triv_pull_pull
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_84.hex_43.Thm_GlobalTheory_exists_isGen_linComb_of_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivRep
variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (F : LB X)
namespace GlobalTheory.TrivRep
theorem _root_.solution {S : Type} [CommRing S] {g : R →+* S} {X' : Scheme.{0}} {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of S)} (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    (q : PrimeSpectrum S) :
    (∃ U : (Spec (CommRingCat.of S)).Opens, q ∈ U ∧ Triv ((F.pull π).pull (f' ⁻¹ᵁ U).ι)) ↔
      ∃ s ∉ q.asIdeal, TrivOn f F _ ((algebraMap S (Localization.Away s)).comp g) := by
  have hr : ∀ s : S, Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))) =
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum S)) := fun s =>
    PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
  constructor
  · rintro ⟨U, hq, t, ht⟩
    obtain ⟨_, ⟨s, rfl⟩, hs, hU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (u := U.1) hq U.isOpen
    refine ⟨s, hs, ?_⟩
    have ht' : Triv (F.pull ((f' ⁻¹ᵁ U).ι ≫ π)) := exists_isGen_linComb_of_pull F _ _ _ t ht
    let l := h.lift (pullback.fst f (Spec.map (CommRingCat.ofHom ((algebraMap S (Localization.Away s)).comp g))))
      (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s))))
      (by rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
    have hl : Set.range l ⊆ Set.range (f' ⁻¹ᵁ U).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      apply hU
      change (l ≫ f') y ∈ _
      rw [h.lift_snd]
      exact (hr s).le ⟨_, rfl⟩
    refine CubeOpen.triv_comp (IsOpenImmersion.lift _ l hl) ?_ ht'
    rw [IsOpenImmersion.lift_fac_assoc]
    exact h.lift_fst _ _ _
  · rintro ⟨s, hs, ht⟩
    refine ⟨PrimeSpectrum.basicOpen s, hs, CubeOpen.triv_pull_pull _ _ ?_⟩
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))) :=
      IsOpenImmersion.of_isLocalization s
    have hsub : Set.range ((f' ⁻¹ᵁ (PrimeSpectrum.basicOpen s)).ι ≫ f') ⊆
        Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))) := by
      rintro _ ⟨y, rfl⟩
      rw [hr]
      exact y.2
    refine CubeOpen.triv_comp (pullback.lift _ (IsOpenImmersion.lift _ _ hsub) ?_) (pullback.lift_fst _ _ _) ht
    rw [CommRingCat.ofHom_comp g, Spec.map_comp, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, h.w]
end GlobalTheory.TrivRep

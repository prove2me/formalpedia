-- Prove2me | solution 1 for GlobalTheory.ReducedUnion.exists_closed_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:57:18.555949+00:00
-- url     : https://prove2.me/submissions/a8bf6673-c8fd-489c-a8c7-ad7646abb88a

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_bc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPieces
import Theorems.hex_82.hex_18.Thm_GlobalTheory_ReducedUnion_isOpenImmersion_of_isImmersion_of_isOpen_range
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ReducedSubgroup_isReduced_subscheme_vanishingIdeal
import Theorems.hex_58.hex_b6.Thm_GlobalTheory_ReducedSubgroup_vanishingIdeal_le_ker
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ReducedUnion
namespace GlobalTheory.ReducedUnion
theorem _root_.solution : ∀ (P : Scheme.{0}) (J : Type) [Finite J] (T : J → Scheme.{0}) (i : ∀ k, T k ⟶ P) (Ω : P.Opens), (∀ k, IsImmersion (i k)) → (∀ k, IsReduced (T k)) → (∀ k, ∃ U : P.Opens, Set.range (i k) = (⋃ k', Set.range (i k')) ∩ (U : Set P)) → (∃ F : Set P, IsClosed F ∧ ⋃ k, Set.range (i k) = F ∩ (Ω : Set P)) → ∃ (U : Scheme.{0}) (j : U ⟶ Ω.toScheme) (e : ∀ k, T k ⟶ U), IsClosedImmersion j ∧ (∀ k, IsOpenImmersion (e k)) ∧ (∀ k, e k ≫ j ≫ Ω.ι = i k) ∧ ⋃ k, Set.range (e k) = Set.univ := by
  intro P J _ T i Ω himm hred hU ⟨F, hF, hFΩ⟩
  have hsub : ∀ k c, i k c ∈ F ∩ (Ω : Set P) := fun k c => by
    rw [← hFΩ]
    exact Set.mem_iUnion.mpr ⟨k, c, rfl⟩
  have hiΩ : ∀ k, Set.range (i k) ⊆ Set.range Ω.ι := fun k => by
    rintro _ ⟨c, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hsub k c).2
  let l : ∀ k, T k ⟶ Ω.toScheme := fun k => IsOpenImmersion.lift Ω.ι (i k) (hiΩ k)
  have hl : ∀ k, l k ≫ Ω.ι = i k := fun k => IsOpenImmersion.lift_fac _ _ _
  let Z : TopologicalSpace.Closeds Ω.toScheme := ⟨Ω.ι ⁻¹' F, hF.preimage Ω.ι.continuous⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let g : I.subscheme ⟶ Ω.toScheme := I.subschemeι
  have hg : Set.range g = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hlZ : ∀ k, Set.range (l k) ⊆ Z := fun k => by
    rintro _ ⟨c, rfl⟩
    change Ω.ι (l k c) ∈ F
    have : Ω.ι (l k c) = i k c := by rw [← hl k]; rfl
    rw [this]
    exact (hsub k c).1
  have hker : ∀ k, g.ker ≤ (l k).ker := fun k => by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact ReducedSubgroup.vanishingIdeal_le_ker (l k) Z (hlZ k)
  let e : ∀ k, T k ⟶ I.subscheme := fun k => IsClosedImmersion.lift g (l k) (hker k)
  have heg : ∀ k, e k ≫ g = l k := fun k => IsClosedImmersion.lift_fac _ _ _
  have hei : ∀ k, e k ≫ g ≫ Ω.ι = i k := fun k => by
    rw [← hl k, ← heg k, Category.assoc]
  have hpt : ∀ k c, (g ≫ Ω.ι) (e k c) = i k c := fun k c => by rw [← hei k]; rfl
  have hinj : Function.Injective (g ≫ Ω.ι) := (g ≫ Ω.ι).isEmbedding.injective
  have hall : ∀ x, (g ≫ Ω.ι) x ∈ ⋃ k, Set.range (i k) := fun x => by
    rw [hFΩ]
    have h1 : g x ∈ (Z : Set Ω.toScheme) := hg ▸ ⟨x, rfl⟩
    exact ⟨h1, (g x).2⟩
  have : IsReduced I.subscheme := ReducedSubgroup.isReduced_subscheme_vanishingIdeal Z
  refine ⟨I.subscheme, g, e, inferInstance, fun k => ?_, hei, ?_⟩
  · have : IsImmersion (e k ≫ g ≫ Ω.ι) := by rw [hei]; infer_instance
    have : IsImmersion (e k) := IsImmersion.of_comp _ (g ≫ Ω.ι)
    obtain ⟨W, hW⟩ := hU k
    refine isOpenImmersion_of_isImmersion_of_isOpen_range _ ?_
    have : Set.range (e k) = (g ≫ Ω.ι) ⁻¹' (W : Set P) := by
      ext x
      constructor
      · rintro ⟨c, rfl⟩
        have : i k c ∈ Set.range (i k) := ⟨c, rfl⟩
        rw [hW, ← hpt] at this
        exact this.2
      · intro hx
        have : (g ≫ Ω.ι) x ∈ Set.range (i k) := by
          rw [hW]
          exact ⟨hall x, hx⟩
        obtain ⟨c, hc⟩ := this
        exact ⟨c, hinj ((hpt k c).trans hc)⟩
    rw [this]
    exact W.isOpen.preimage (g ≫ Ω.ι).continuous
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, c, hc⟩ := Set.mem_iUnion.mp (hall x)
    exact Set.mem_iUnion.mpr ⟨k, c, hinj ((hpt k c).trans hc)⟩
end GlobalTheory.ReducedUnion

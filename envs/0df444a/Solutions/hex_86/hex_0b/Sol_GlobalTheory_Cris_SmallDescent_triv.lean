-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:58.120213+00:00
-- url     : https://prove2.me/submissions/07a46e6d-90e9-4291-9e72-f34a5cfa89d1

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_Cris_SmallDescent_exists_isLoc
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_Cris_SmallDescent_IsLoc_hom_ext
import Theorems.hex_03.hex_3c.Thm_GlobalTheory_Cris_SmallDescent_Gen_map
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_Cris_SmallDescent_Gen_sep
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_Cris_SmallDescent_Gen_glue
import Theorems.hex_c0.hex_dd.Thm_GlobalTheory_Cris_SmallDescent_Gen_cech
import Theorems.hex_10.hex_de.Thm_GlobalTheory_Cris_SmallDescent_isSmall_of_hom
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_Cris_SmallDescent_exists_gen
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_Cris_SmallDescent_sep
import Theorems.hex_4d.hex_a2.Thm_GlobalTheory_Cris_SmallDescent_glue
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤)
    (f : ∀ {S S' : Thick κ s} (_ : S ⟶ S'), IsSmall κ s U S → S'.B)
    (hf : ∀ {S S' S'' : Thick κ s} (u : S ⟶ S') (v : S' ⟶ S'') h h',
      f (u ≫ v) h = v.φ (f u h) + f v h') (T : Thick κ s) :
    ∃ e : ∀ (S : Thick κ s) (_ : T ⟶ S), IsSmall κ s U S → S.B,
      ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h',
        f u h = e S' (a ≫ u) h' - u.φ (e S a h) := by
  obtain ⟨ι, _, b, hb, hs⟩ := exists_gen hU T
  choose L j hj using fun i ↦ exists_isLoc T (b i)
  choose ψ hψ using fun i ↦ (hj i).2.2.2
  have hL : ∀ i, IsSmall κ s U (L i) := fun i ↦ hs _ (j i) ⟨i, (hj i).1⟩
  have key : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') i hi hi',
      f (ψ i S' (a ≫ u) hi') (hL i) = u.φ (f (ψ i S a hi) (hL i)) + f u (hs S a ⟨i, hi⟩) :=
    fun S S' a u i hi hi' ↦ by
      rw [← hf, (hj i).hom_ext (ψ := ψ i S' (a ≫ u) hi') (ψ' := ψ i S a hi ≫ u)
        (by rw [hψ, ← Category.assoc, hψ])]
  obtain ⟨e, he⟩ := hb.cech (fun S a i hi ↦ f (ψ i S a hi) (hL i))
    fun S S' a u i j hi hj hi' hj' ↦ by
      rw [key S S' a u i hi, key S S' a u j hj, map_sub]; ring
  have he' : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h' k,
      f u k = e S' (a ≫ u) h' - u.φ (e S a h) := by
    rintro S S' a u ⟨i, hi⟩ h' k
    have hi' : IsUnit ((a ≫ u).φ (b i)) := hi.map u.φ
    have := he S S' a u i hi hi'
    rw [key S S' a u i hi hi', map_sub] at this
    linear_combination (exp := 1) -this
  have ex : ∀ (S : Thick κ s) (a : T ⟶ S) (h : IsSmall κ s U S), ∃ t : S.B,
      ∀ (S' : Thick κ s) (v : S ⟶ S') k, v.φ t = e S' (a ≫ v) k - f v h := fun S a h ↦
    (hb.map a).glue (fun S' v k ↦ e S' (a ≫ v) k - f v h) fun S' S'' v w k k' ↦ by
      have := he' S' S'' (a ≫ v) w k (by rw [Category.assoc]; exact k') (isSmall_of_hom v h)
      simp only [Category.assoc] at this
      rw [map_sub, hf v w h (isSmall_of_hom v h), this]
      ring
  choose E hE using ex
  refine ⟨E, fun S S' a u h h' ↦ (hb.map (a ≫ u)).sep fun S'' v k ↦ ?_⟩
  have h1 := hE S' (a ≫ u) h' S'' v k
  have h2 := hE S a h S'' (u ≫ v) k
  simp only [Category.assoc] at h1
  rw [Thick.comp_φ, hf u v h h'] at h2
  rw [map_sub, h1, h2]
  ring
end GlobalTheory.Cris.SmallDescent

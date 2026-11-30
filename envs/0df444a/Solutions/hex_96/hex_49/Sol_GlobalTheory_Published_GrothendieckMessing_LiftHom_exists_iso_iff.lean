-- Prove2me | solution 1 for GlobalTheory.Published.GrothendieckMessing.LiftHom.exists_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:54.73881+00:00
-- url     : https://prove2.me/submissions/63f808e5-ba3a-470d-bad1-a85f24ca8627

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Theorems.hex_7c.hex_1b.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_exists_iff
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_31.hex_56.Thm_GlobalTheory_DeRham_push_mem_liftFil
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}
namespace GlobalTheory.Published.GrothendieckMessing
namespace LiftHom
theorem _root_.solution (H : LiftHom κ π) (h : IsGrpPullback A₀ A (spMap π) i)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (h' : IsGrpPullback A₀ A' (spMap π) i') (hA' : IsAbelianScheme A')
    (hg' : SmoothOfRelativeDimension g' A'.hom) :
    (∃ e : A ≅ A', IsMonHom e.hom ∧ i ≫ e.hom.left = i') ↔ liftFil κ h = liftFil κ h' := by
  have hid : ∀ d : Crys κ (spMap π) A₀, push κ (spMap π) (𝟙 A₀) d = d := fun d ↦ by
    rw [push_id]; rfl
  constructor
  · rintro ⟨e, _, he⟩
    have he' : i' ≫ e.inv.left = i := by
      rw [← he, Category.assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left, Category.comp_id]
    refine le_antisymm (fun d hd ↦ ?_) fun d hd ↦ ?_
    · exact hid d ▸ push_mem_liftFil κ h h' (𝟙 A₀) e.hom (by simpa using he) hd
    · exact hid d ▸ push_mem_liftFil κ h' h (𝟙 A₀) e.inv (by simpa using he') hd
  · intro e
    obtain ⟨f, _, ef⟩ := (H.exists_iff h hA hg h' hA' hg' (𝟙 A₀)).2 fun d hd ↦ by
      rw [hid, ← e]; exact hd
    obtain ⟨f', _, ef'⟩ := (H.exists_iff h' hA' hg' h hA hg (𝟙 A₀)).2 fun d hd ↦ by
      rw [hid, e]; exact hd
    rw [Over.id_left, Category.id_comp] at ef ef'
    refine ⟨⟨f, f', H.unique h hA hg h hA hg (𝟙 A₀) ?_ (by simp),
      H.unique h' hA' hg' h' hA' hg' (𝟙 A₀) ?_ (by simp)⟩, inferInstance, ef⟩
    · rw [Over.comp_left, ← Category.assoc, ef, ef', Over.id_left, Category.id_comp]
    · rw [Over.comp_left, ← Category.assoc, ef', ef, Over.id_left, Category.id_comp]
end LiftHom
end GlobalTheory.Published.GrothendieckMessing

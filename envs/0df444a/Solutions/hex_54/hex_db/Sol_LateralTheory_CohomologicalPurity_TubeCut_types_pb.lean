-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.types_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:56.533211+00:00
-- url     : https://prove2.me/submissions/1fb00860-0f44-409b-863a-e30e71149386

import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
import Definitions.hex_63.hex_9e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {A : Type} {E : A → Type} {P Y G : Type} (ι : ∀ a, E a ⟶ P) (hP : Nonempty (IsColimit (Cofan.mk P ι)))
    (p : P ⟶ Y) (g : G ⟶ Y) (e : ∀ a, E a ⟶ Y) (he : ∀ a, ι a ≫ p = e a)
    {Q : Type} (fst : Q ⟶ P) (snd : Q ⟶ G) (w : fst ≫ p = snd ≫ g) (hQ : IsLimit (PullbackCone.mk fst snd w))
    {Q' : A → Type} (fst' : ∀ a, Q' a ⟶ E a) (snd' : ∀ a, Q' a ⟶ G) (w' : ∀ a, fst' a ≫ e a = snd' a ≫ g)
    (hQ' : ∀ a, IsLimit (PullbackCone.mk (fst' a) (snd' a) (w' a)))
    (j : ∀ a, Q' a ⟶ Q) (hj1 : ∀ a, j a ≫ fst = fst' a ≫ ι a) (hj2 : ∀ a, j a ≫ snd = snd' a) :
    Nonempty (IsColimit (Cofan.mk Q j)) := by
  rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma] at hP ⊢
  have J1 : ∀ a y, fst (j a y) = ι a (fst' a y) := fun a y => ConcreteCategory.congr_hom (hj1 a) y
  have J2 : ∀ a y, snd (j a y) = snd' a y := fun a y => ConcreteCategory.congr_hom (hj2 a) y
  constructor
  · rintro ⟨a, y⟩ ⟨b, z⟩ hyz
    have hyz' : j a y = j b z := hyz
    have h1 : ι a (fst' a y) = ι b (fst' b z) := by rw [← J1, ← J1, hyz']
    have h2 : snd' a y = snd' b z := by rw [← J2, ← J2, hyz']
    have h3 := hP.1 (a₁ := ⟨a, fst' a y⟩) (a₂ := ⟨b, fst' b z⟩) h1
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.mp h3
    have h4' : fst' a y = fst' a z := eq_of_heq h4
    have : y = z := PullbackCone.IsLimit.type_ext (hQ' a) h4' h2
    subst this; rfl
  · intro q
    obtain ⟨⟨a, u⟩, hu⟩ := hP.2 (fst q)
    have hu' : ι a u = fst q := hu
    have hc : e a u = g (snd q) := by
      rw [← ConcreteCategory.congr_hom (he a) u]
      change p (ι a u) = g (snd q)
      rw [hu']
      exact ConcreteCategory.congr_hom w q
    let y : Q' a := (PullbackCone.IsLimit.equivPullbackObj (hQ' a)).symm ⟨(u, snd q), hc⟩
    have y1 : fst' a y = u := PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst (hQ' a) _
    have y2 : snd' a y = snd q := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd (hQ' a) _
    refine ⟨⟨a, y⟩, ?_⟩
    change j a y = q
    refine PullbackCone.IsLimit.type_ext hQ ?_ ?_
    · change fst (j a y) = fst q
      rw [J1, y1, hu']
    · change snd (j a y) = snd q
      rw [J2, y2]
end LateralTheory.CohomologicalPurity.TubeCut

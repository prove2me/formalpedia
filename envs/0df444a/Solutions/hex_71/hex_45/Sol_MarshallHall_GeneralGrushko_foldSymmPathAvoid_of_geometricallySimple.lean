-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmPathAvoid_of_geometricallySimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:15.649161+00:00
-- url     : https://prove2.me/submissions/aed56000-a5f3-4f6d-b888-96b7d26ca192

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_19.hex_b5.Thm_MarshallHall_GeneralGrushko_symmAllArrow_eq_oriented_or_reverse
import Theorems.hex_56.hex_98.Thm_MarshallHall_GeneralGrushko_symmPathEdges_comp
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    {a c b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b)
    (hsimple : GeometricallySimple (qV := qV) (e.toPath.comp q)) :
    foldSymmPathAvoid (symmOrientedArrow e) q := by
  let e₀ := symmOrientedArrow e
  have hsimple' : List.Pairwise (fun x y : AllArrow (V := V) =>
      x ≠ y ∧ x ≠ allArrowReverse y)
      (symmAllArrow e :: symmPathEdges (qV := qV) q) := by
    change List.Pairwise (fun x y : AllArrow (V := V) =>
      x ≠ y ∧ x ≠ allArrowReverse y)
      (symmPathEdges (qV := qV) (e.toPath.comp q)) at hsimple
    rw [symmPathEdges_comp, symmPathEdges_toPath] at hsimple
    simpa using hsimple
  have hfirst : ∀ z ∈ symmPathEdges (qV := qV) q,
      symmAllArrow e ≠ z ∧ symmAllArrow e ≠ allArrowReverse z := by
    intro z hz
    exact (List.pairwise_cons.mp hsimple').1 z hz
  have hfirst' : ∀ z ∈ symmPathEdges (qV := qV) q,
      z ≠ e₀ ∧ z ≠ allArrowReverse e₀ := by
    intro z hz
    change z ≠ symmOrientedArrow e ∧
      z ≠ allArrowReverse (symmOrientedArrow e)
    have h := hfirst z hz
    have hor := symmAllArrow_eq_oriented_or_reverse (qV := qV) e
    constructor
    · intro hz₀
      rcases hor with hor | hor
      · exact h.1 (hor.trans hz₀.symm)
      · exact h.2 (hor.trans (congrArg (allArrowReverse (V := V)) hz₀).symm)
    · intro hz₀
      rcases hor with hor | hor
      · apply h.2
        calc
          symmAllArrow e = symmOrientedArrow e := hor
          _ = allArrowReverse (allArrowReverse (symmOrientedArrow e)) :=
            (allArrowReverse_reverse (symmOrientedArrow e)).symm
          _ = allArrowReverse z := by rw [hz₀]
      · apply h.1
        exact hor.trans hz₀.symm
  have havoid_aux : ∀ {x y : Symmetrify V}
      (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y),
      (∀ z ∈ symmPathEdges (qV := qV) p,
        z ≠ e₀ ∧ z ≠ allArrowReverse e₀) →
      foldSymmPathAvoid e₀ p := by
    intro x y p
    induction p with
    | nil =>
        intro _
        simp [foldSymmPathAvoid]
    | cons p f ih =>
        intro hp
        have htail : ∀ z ∈ symmPathEdges (qV := qV) p,
            z ≠ e₀ ∧ z ≠ allArrowReverse e₀ := by
          intro z hz
          apply hp z
          simp [symmPathEdges, hz]
        have hf : symmAllArrow f ≠ e₀ ∧
            symmAllArrow f ≠ allArrowReverse e₀ := by
          apply hp
          simp [symmPathEdges]
        simpa [foldSymmPathAvoid] using ⟨ih htail, hf.1, hf.2⟩
  apply havoid_aux q
  intro z hz
  exact hfirst' z hz
end MarshallHall.GeneralGrushko

-- Prove2me | solution 1 for RudnevIncidence.PointPlane.lemma_6_a
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:12:48.403941+00:00
-- url     : https://prove2.me/submissions/2ef393a3-1db8-4468-acac-b34b666f83bf

import Mathlib
import Definitions.hex_f5.hex_88.Def_RudnevIncidence_PointPlane_Setting

set_option autoImplicit false

namespace RudnevIncidence.PointPlane

open Classical Projectivization
open scoped LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

lemma recip_eq_det (a b c d : Fin 4 → F) :
    recip (plucker a b) (plucker c d) = (Matrix.of ![a, b, c, d]).det := by
  simp [recip, plucker, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove, Matrix.submatrix]
  ring

/-- Four vectors annihilated by a common nonzero covector have vanishing determinant. -/
lemma recip_eq_zero_of_perp (p : Fin 4 → F) (hp : p ≠ 0) (a b c d : Fin 4 → F)
    (ha : a ⬝ᵥ p = 0) (hb : b ⬝ᵥ p = 0) (hc : c ⬝ᵥ p = 0) (hd : d ⬝ᵥ p = 0) :
    recip (plucker a b) (plucker c d) = 0 := by
  rw [recip_eq_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨p, hp, ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, ha, hb, hc, hd]

lemma klein_add (x y : Fin 6 → F) : klein (x + y) = klein x + klein y + recip x y := by
  simp only [klein, recip, Pi.add_apply]; ring

lemma klein_smul (c : F) (x : Fin 6 → F) : klein (c • x) = c ^ 2 * klein x := by
  simp only [klein, Pi.smul_apply, smul_eq_mul]; ring

lemma recip_add_right (x y z : Fin 6 → F) : recip x (y + z) = recip x y + recip x z := by
  simp only [recip, Pi.add_apply]; ring

lemma recip_smul_right (c : F) (x y : Fin 6 → F) : recip x (c • y) = c * recip x y := by
  simp only [recip, Pi.smul_apply, smul_eq_mul]; ring

lemma recip_symm (x y : Fin 6 → F) : recip x y = recip y x := by
  simp only [recip]; ring

lemma recip_zero_right (x : Fin 6 → F) : recip x 0 = 0 := by simp [recip]

/-- `recip L ·` vanishes on the span of a set on which it vanishes. -/
lemma recip_span_right (L : Fin 6 → F) (s : Set (Fin 6 → F)) (h : ∀ M ∈ s, recip L M = 0) :
    ∀ M ∈ Submodule.span F s, recip L M = 0 := by
  intro M hM
  induction hM using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact recip_zero_right L
  | add x y _ _ hx hy => rw [recip_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [recip_smul_right, hx, mul_zero]

/-- The Klein form vanishes on the span of a set of Klein points that are pairwise polar. -/
lemma klein_span (s : Set (Fin 6 → F)) (h0 : ∀ L ∈ s, klein L = 0)
    (h1 : ∀ L ∈ s, ∀ M ∈ s, recip L M = 0) : ∀ L ∈ Submodule.span F s, klein L = 0 := by
  have h2 : ∀ L ∈ Submodule.span F s, ∀ M ∈ Submodule.span F s, recip L M = 0 := by
    intro L hL M hM
    have hs : ∀ N ∈ s, recip L N = 0 := by
      intro N hN
      rw [recip_symm]
      exact recip_span_right N s (fun M' hM' => h1 N hN M' hM') L hL
    exact recip_span_right L s hs M hM
  intro L hL
  induction hL using Submodule.span_induction with
  | mem x hx => exact h0 x hx
  | zero => simp [klein]
  | add x y hxs hys hx hy => rw [klein_add, hx, hy, h2 x hxs y hys]; ring
  | smul c x _ hx => rw [klein_smul, hx, mul_zero]

end RudnevIncidence.PointPlane

open Classical Projectivization in
open scoped LinearAlgebra.Projectivization in
open RudnevIncidence.PointPlane in
theorem solution {F : Type*} [Field F] (q u : Fin 4 → F)
    (hqu : LinearIndependent F ![q, u]) :
    (∀ x : ℙ F (Fin 4 → F), x.rep ∈ Submodule.span F {q, u} →
      alphaPlane x ≤ tangentHyperplane (plucker q u) ∧ ∀ L ∈ alphaPlane x, klein L = 0) ∧
    (∀ π : ℙ F (Fin 4 → F), (∀ w ∈ Submodule.span F {q, u}, w ⬝ᵥ π.rep = 0) →
      betaPlane π ≤ tangentHyperplane (plucker q u) ∧ ∀ L ∈ betaPlane π, klein L = 0) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun π hπ => ⟨?_, ?_⟩⟩
  · -- the α-plane of a point on the line lies in the tangent hyperplane
    unfold alphaPlane
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    simp only [SetLike.mem_coe]
    rw [mem_tangentHyperplane_iff, ← hab]
    simp [recip, plucker]
    ring
  · unfold alphaPlane
    refine klein_span _ ?_ ?_
    · rintro _ ⟨v, rfl⟩
      simp [klein, plucker]; ring
    · rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩
      simp [recip, plucker]; ring
  · unfold betaPlane
    rw [Submodule.span_le]
    rintro _ ⟨a, b, ha, hb, rfl⟩
    simp only [SetLike.mem_coe]
    rw [mem_tangentHyperplane_iff]
    exact recip_eq_zero_of_perp π.rep π.rep_nonzero q u a b
      (hπ q (Submodule.subset_span (by simp))) (hπ u (Submodule.subset_span (by simp))) ha hb
  · unfold betaPlane
    refine klein_span _ ?_ ?_
    · rintro _ ⟨a, b, -, -, rfl⟩
      simp [klein, plucker]; ring
    · rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨c, d, hc, hd, rfl⟩
      exact recip_eq_zero_of_perp π.rep π.rep_nonzero a b c d ha hb hc hd

#print axioms solution

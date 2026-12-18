-- Prove2me | solution 1 for Blackadar.stablyFinite_of_RFD
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:54:03.215245+00:00
-- url     : https://prove2.me/submissions/b46033bc-d351-43f3-b14a-fafcb6636f77

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Matrix.Composition

namespace RFDProof

/-- Each nonzero element survives in some finite complex matrix representation.
There is no requirement that the representation preserve the identity. -/
def RFD (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] : Prop :=
  ∀ a : A, a ≠ 0 → ∃ (I : Type) (_ : Fintype I)
    (π : A →⋆ₙₐ[ℂ] Matrix I I ℂ), π a ≠ 0

section Permanence
variable {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B]

/-- The subalgebra assertion of V.2.1.10 in embedding form. -/
theorem RFD.of_injective (h : RFD B) (f : A →⋆ₙₐ[ℂ] B)
    (hf : Function.Injective f) : RFD A := by
  intro a ha
  obtain ⟨I, inst, π, hπ⟩ := h (f a) (fun he => ha (hf (he.trans (map_zero f).symm)))
  exact ⟨I, inst, π.comp f, hπ⟩

variable {I : Type} [Fintype I]

/-- Apply a representation entrywise and flatten the block matrix. -/
def amplify (π : A →⋆ₙₐ[ℂ] Matrix I I ℂ) (J : Type) [Fintype J] :
    Matrix J J A →⋆ₙₐ[ℂ] Matrix (J × I) (J × I) ℂ where
  toFun X := Matrix.compRingEquiv J I ℂ (X.map π)
  map_zero' := by rw [Matrix.map_zero _ (map_zero π), map_zero]
  map_add' X Y := by
    change Matrix.compRingEquiv J I ℂ ((X + Y).map π) = _
    rw [Matrix.map_add _ (map_add π), map_add]
  map_mul' X Y := by rw [Matrix.map_mul, map_mul]
  map_smul' c X := by
    ext ⟨i,k⟩ ⟨j,l⟩
    exact congrArg (fun M : Matrix I I ℂ => M k l) (map_smul π c (X i j))
  map_star' X := by
    ext ⟨i,k⟩ ⟨j,l⟩
    exact congrArg (fun M : Matrix I I ℂ => M k l) (map_star π (X j i))

/-- The matrix-algebra assertion of V.2.1.10. A single nonzero entry
determines which representation to amplify. -/
theorem RFD.matrix (h : RFD A) (J : Type) [Fintype J] : RFD (Matrix J J A) := by
  intro X hx
  have hn : ∃ i j, X i j ≠ 0 := by
    by_contra! hzero
    exact hx (Matrix.ext fun i j => hzero i j)
  obtain ⟨i, j, hij⟩ := hn
  obtain ⟨I, inst, π, hπ⟩ := h (X i j) hij
  refine ⟨J × I, inferInstance, amplify π J, ?_⟩
  intro he
  apply hπ
  ext k l
  exact congrArg (fun M : Matrix (J × I) (J × I) ℂ => M (i,k) (j,l)) he

end Permanence

/-- In a directly finite ring, inverses relative to an idempotent can be
reversed by adding its complementary idempotent to both factors. -/
private theorem reverse_corner {R : Type*} [Ring R] [IsDedekindFiniteMonoid R]
    (x y p : R) (hxy : x * y = p) (hpp : p * p = p)
    (hxp : x * p = x) (hpy : p * y = y)
    (hyp : y * p = y) (hpx : p * x = x) : y * x = p := by
  have hc : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
  have h : (x + (1 - p)) * (y + (1 - p)) = 1 := by
    rw [add_mul, mul_add, mul_add, hc, hxy, mul_sub, mul_one, hxp, sub_self,
      sub_mul, one_mul, hpy, sub_self, add_zero, zero_add, add_sub_cancel]
  have hr := mul_eq_one_symm h
  rw [add_mul, mul_add, mul_add, hc, mul_sub, mul_one, hyp, sub_self,
      sub_mul, one_mul, hpx, sub_self, add_zero, zero_add] at hr
  exact add_right_cancel (hr.trans (add_sub_cancel p 1).symm)

/-- Blackadar V.2.1.13. Every unital residually finite-dimensional
C*-algebra is stably finite. -/
theorem finite_all_sizes {A : Type*} [CStarAlgebra A] (h : RFD A) :
    IsStablyFiniteRing A := by
  constructor
  intro n
  constructor
  intro X Y hxy
  by_contra hyx
  obtain ⟨I, inst, π, hπ⟩ := h.matrix (Fin n) (Y * X - 1) (sub_ne_zero.mpr hyx)
  classical
  apply hπ
  rw [map_sub, map_mul, sub_eq_zero]
  apply reverse_corner (π X) (π Y) (π 1)
  all_goals rw [← map_mul]; simp [hxy]

/-- A version using a given separating family, with the one-sided inverse
condition written out and arbitrary finite matrix sizes in the family. -/
theorem reverse_inverse_of_separating_representations
    {A : Type*} [CStarAlgebra A] {T : Type*} (d : T → ℕ)
    (ρ : ∀ t, A →⋆ₙₐ[ℂ] Matrix (Fin (d t)) (Fin (d t)) ℂ)
    (sep : ∀ a : A, (∀ t, ρ t a = 0) → a = 0)
    (n : ℕ) (X Y : Matrix (Fin n) (Fin n) A) (hxy : X * Y = 1) :
    Y * X = 1 := by
  have hr : RFD A := by
    intro a ha
    have hex : ∃ t, ρ t a ≠ 0 := by
      by_contra! hz
      exact ha (sep a hz)
    obtain ⟨t, ht⟩ := hex
    exact ⟨Fin (d t), inferInstance, ρ t, ht⟩
  let : IsStablyFiniteRing A := finite_all_sizes hr
  exact mul_eq_one_symm hxy

end RFDProof

theorem solution {A : Type*} [CStarAlgebra A]
    (h : ∀ a : A, a ≠ 0 → ∃ (I : Type) (_ : Fintype I)
      (π : A →⋆ₙₐ[ℂ] Matrix I I ℂ), π a ≠ 0) :
    IsStablyFiniteRing A := by
  exact RFDProof.finite_all_sizes h

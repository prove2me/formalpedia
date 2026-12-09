-- Prove2me | solution 1 for MultilinearMap.deg_eval_poly_of_quadratic_relation
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:31:48.690235+00:00
-- url     : https://prove2.me/submissions/83abf67c-7a7b-4775-a8e8-7a69c9051981

import Mathlib

set_option autoImplicit false

/-!
Degree polynomiality from the quadratic relation (the algebraic core of "deg (n a + b) is a polynomial in n of degree
at most 2g" and "deg n = n ^ (2g)" for endomorphisms of an abelian variety). Self-contained (Mathlib only).
-/

namespace UploadDegPoly

open Polynomial

variable {M : Type*} [AddCommGroup M] {g : ℕ}

/-- The numerical kernel of a `g`-linear form: the classes `u` with `I (w₁, …, u, …, w_g) = 0` in every slot. -/
def numKer (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ) : AddSubgroup M where
  carrier := {u | ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0}
  zero_mem' := fun w i => I.map_update_zero w i
  add_mem' {u v} hu hv w i := by
    have hu' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 := hu
    have hv' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i v) = 0 := hv
    rw [I.map_update_add, hu' w i, hv' w i, add_zero]
  neg_mem' {u} hu w i := by
    have hu' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 := hu
    rw [I.map_update_neg, hu' w i, neg_zero]

theorem mem_numKer {I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ} {u : M} :
    u ∈ numKer I ↔ ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 :=
  Iff.rfl

/-- A `g`-linear form over `ℤ` from a function that is additive in each slot (for example `IntersectB.iform`). -/
def formOfAdd (f : (Fin g → M) → ℤ)
    (hf : ∀ (w : Fin g → M) (i : Fin g) (x y : M),
      f (Function.update w i (x + y)) = f (Function.update w i x) + f (Function.update w i y)) :
    MultilinearMap ℤ (fun _ : Fin g => M) ℤ :=
  MultilinearMap.mk' f hf (fun w i k x =>
    map_zsmul (AddMonoidHom.mk' (fun y => f (Function.update w i y)) (hf w i)) k x)

theorem formOfAdd_apply (f : (Fin g → M) → ℤ)
    (hf : ∀ (w : Fin g → M) (i : Fin g) (x y : M),
      f (Function.update w i (x + y)) = f (Function.update w i x) + f (Function.update w i y))
    (w : Fin g → M) : formOfAdd f hf w = f w :=
  rfl

variable (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)

/-- Adding a numerically trivial class does not change the self-intersection. -/
theorem map_add_of_mem {u : M} (hu : u ∈ numKer I) (y : M) :
    I (fun _ => u + y) = I (fun _ => y) := by
  have h := I.map_add_univ (fun _ => u) (fun _ => y)
  rw [show ((fun _ : Fin g => u) + fun _ => y) = fun _ => u + y from rfl] at h
  rw [h, Finset.sum_eq_single (∅ : Finset (Fin g))]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have he : Function.update (s.piecewise (fun _ => u) (fun _ => y)) i u =
        s.piecewise (fun _ => u) (fun _ => y) :=
      Function.update_eq_self_iff.mpr (by simp [Finset.piecewise_eq_of_mem _ _ _ hi])
    rw [← he]
    exact hu _ i
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Numerically equivalent classes have the same self-intersection. -/
theorem self_eq_of_sub_mem {x y : M} (h : x - y ∈ numKer I) : I (fun _ => x) = I (fun _ => y) := by
  have := map_add_of_mem I h y
  rwa [sub_add_cancel] at this

/-- Milne 10.12, the algebraic core: `n ↦ ((n² x + n y + z)^g)` is a polynomial of degree `≤ 2g`. -/
theorem exists_poly (x y z : M) : ∃ P : ℤ[X], P.natDegree ≤ 2 * g ∧
    ∀ n : ℤ, I (fun _ => n ^ 2 • x + n • y + z) = P.eval n := by
  let v : Fin 3 → M := ![z, y, x]
  refine ⟨∑ r : Fin g → Fin 3, C (I (fun i => v (r i))) * X ^ (∑ i, (r i : ℕ)), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    calc ∑ i, (r i : ℕ) ≤ ∑ _i : Fin g, 2 :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (r i).isLt
      _ = 2 * g := by simp [mul_comm]
  · intro n
    have hv : (fun _ : Fin g => n ^ 2 • x + n • y + z) =
        fun _ => ∑ j : Fin 3, n ^ (j : ℕ) • v j := by
      funext _
      simp [v, Fin.sum_univ_succ]
      abel
    rw [hv, I.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [I.map_smul_univ (fun i => n ^ (r i : ℕ)) (fun i => v (r i))]
    simp [Finset.prod_pow_eq_pow_sum, mul_comm]

variable {R : Type*} [Ring R]

/-- `deg 1 = 1` from the projection formula. -/
theorem deg_one_of_proj (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1)) : deg 1 = 1 := by
  have h := hproj 1
  have h1 : ((deg 1 : ℕ) : ℤ) = 1 := by
    have := mul_right_cancel₀ hD (h.symm.trans (one_mul _).symm)
    exact this
  exact_mod_cast h1

/-- **Milne Lemma 10.12 / Prop. 10.13 (L37), (D2) first half.** `n ↦ deg (n a + b)` is a polynomial in `n ∈ ℤ`
of degree `≤ 2g` with rational coefficients. -/
theorem deg_poly_of_quad (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ n : ℤ, c (n * a + b) - (n ^ 2 • c a + n • e + c b) ∈ numKer I)
    (a b : R) : ∃ P : ℚ[X], P.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, (deg (n * a + b) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨e, he⟩ := hquad a b
  obtain ⟨P, hPdeg, hP⟩ := exists_poly I (c a) e (c b)
  refine ⟨C ((I (fun _ => c 1) : ℚ)⁻¹) * P.map (Int.castRingHom ℚ), ?_, fun n => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hPdeg)
  · have h1 := hproj (n * a + b)
    rw [self_eq_of_sub_mem I (he n), hP n] at h1
    have hd : ((I (fun _ => c 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD
    rw [eval_mul, eval_C, eval_intCast_map, Int.cast_id, h1, map_mul, map_natCast, eq_intCast]
    field_simp

/-- **(D2) second half.** For symmetric `D` (quadratic relation with the `n²` coefficient, and `0^* D ≡ 0`):
`deg n = n ^ (2g)`. -/
theorem deg_natCast_of_quad (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ n : ℤ, c (n * a + b) - (n ^ 2 • c a + n • e + c b) ∈ numKer I)
    (hzero : c 0 ∈ numKer I) (n : ℕ) : deg (n : R) = n ^ (2 * g) := by
  obtain ⟨e, he⟩ := hquad 1 0
  have h1 := he 1
  simp only [Int.cast_one, one_mul, add_zero, one_pow, one_smul] at h1
  have he0 : e ∈ numKer I := by
    have : e = -(c 1 - (c 1 + e + c 0)) - c 0 := by abel
    rw [this]
    exact sub_mem (neg_mem h1) hzero
  have hn := he n
  simp only [Int.cast_natCast, mul_one, add_zero] at hn
  have hk : c (n : R) - ((n : ℤ) ^ 2 • c 1) ∈ numKer I := by
    have : c (n : R) - (n : ℤ) ^ 2 • c 1 =
        (c (n : R) - ((n : ℤ) ^ 2 • c 1 + (n : ℤ) • e + c 0)) + ((n : ℤ) • e + c 0) := by abel
    rw [this]
    exact add_mem hn (add_mem (zsmul_mem he0 _) hzero)
  have h2 := hproj (n : R)
  rw [self_eq_of_sub_mem I hk, I.map_smul_univ (fun _ => ((n : ℤ) ^ 2)) (fun _ => c 1)] at h2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := mul_right_cancel₀ hD h2
  have h4 : ((deg (n : R) : ℕ) : ℤ) = ((n ^ (2 * g) : ℕ) : ℤ) := by
    rw [← h3]
    push_cast
    rw [← pow_mul]
  exact_mod_cast h4

end UploadDegPoly

theorem solution
    {M : Type*} [AddCommGroup M] {g : ℕ} (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)
    {R : Type*} [Ring R] (c : R → M) (deg : R → ℕ)
    (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a : R, I (fun _ => c a) = (deg a : ℤ) * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ (n : ℤ) (w : Fin g → M) (i : Fin g),
      I (Function.update w i (c ((n : R) * a + b) - (n ^ 2 • c a + n • e + c b))) = 0)
    (hzero : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i (c 0)) = 0) :
    (∀ a b : R, ∃ P : Polynomial ℚ, P.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, (deg ((n : R) * a + b) : ℚ) = P.eval (n : ℚ)) ∧
    ∀ n : ℕ, deg (n : R) = n ^ (2 * g) := by
  have hq : ∀ a b : R, ∃ e : M, ∀ n : ℤ,
      c ((n : R) * a + b) - (n ^ 2 • c a + n • e + c b) ∈ UploadDegPoly.numKer I :=
    fun a b => (hquad a b).imp fun e he n => UploadDegPoly.mem_numKer.mpr (he n)
  exact ⟨fun a b => UploadDegPoly.deg_poly_of_quad I c deg hD hproj hq a b,
    fun n => UploadDegPoly.deg_natCast_of_quad I c deg hD hproj hq (UploadDegPoly.mem_numKer.mpr hzero) n⟩

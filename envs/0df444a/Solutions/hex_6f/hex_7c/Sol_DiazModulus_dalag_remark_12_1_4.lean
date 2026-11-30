-- Prove2me | solution 1 for DiazModulus.dalag_remark_12_1_4
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:48:38.797141+00:00
-- url     : https://prove2.me/submissions/8354cafe-7ed1-4084-8a0c-4141dff83dcc

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_ad.hex_13.Thm_DiazModulus_matrix_rank_le_of_zero_block

open Complex ComplexConjugate

/-! # DALAG, the boxed consequence of the Remark of p. 427

Let `E` be a `k`-subspace of a field `K ⊇ k` with Property (A B; C 0): every non-zero matrix with entries in `E` is
`k`-equivalent to a block matrix `(A B; C 0)` with `A` square and regular. Then the rank of any matrix `M` with
entries in `E` is at least half its structural rank. The structural rank is computed from any presentation
`M = Σⱼ eⱼ Nⱼ` with `e₁, …, e_m` linearly independent over `k` and `Nⱼ` over `k`, as the rank of `Σⱼ Xⱼ Nⱼ` over
`k(X₁, …, X_m)`; sending `eⱼ` to `Xⱼ` is an injective `k`-linear map on the span of the entries, so this is the
structural rank of the definition.

For `M = 0` every `Nⱼ` vanishes and both sides are `0`. Otherwise take `P`, `Q` over `k` with `P M Q = (A B; C 0)`,
`A` regular of size `r`: then `r ≤ rank M`. Each entry of `P M Q` is `Σⱼ eⱼ (P Nⱼ Q)ᵢⱼ`, so by the independence of
the `eⱼ` every `P Nⱼ Q` vanishes on the zero block, hence so does `P (Σⱼ Xⱼ Nⱼ) Q`. A matrix whose entries vanish
when both indices are at least `r` has rank at most `2r`: its `r` columns of index below `r` span a space of
dimension at most `r`, and its other columns have non-zero entries only in the rows of index below `r`. So the
structural rank is at most `2r ≤ 2 rank M`. -/

namespace RC12_Box
open DiazModulus

/-- Conjugating a presentation by matrices over `k`, entrywise. -/
theorem conj_entry {k R : Type*} [Field k] [CommRing R] [Algebra k R] {s t m : ℕ} (c : Fin m → R)
    (N : Fin m → Matrix (Fin s) (Fin t) k) (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k)
    (a : Fin s) (b : Fin t) :
    (P.map (algebraMap k R) * (∑ j, c j • (N j).map (algebraMap k R)) * Q.map (algebraMap k R)) a b =
      ∑ j, c j * algebraMap k R ((P * N j * Q) a b) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]

/-- A matrix over `k` invertible stays invertible over a `k`-algebra. -/
theorem isUnit_det_map {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) k) (hP : IsUnit P.det) : IsUnit (P.map (algebraMap k R)).det := by
  have h := RingHom.map_det (algebraMap k R) P
  rw [RingHom.mapMatrix_apply] at h
  rw [← h]
  exact hP.map _

/-- A matrix over a field vanishing for `i, j ≥ r` has rank at most `2r`. -/
theorem rank_le_two_mul {F : Type*} [Field F] {s t r : ℕ} (hrs : r ≤ s) (A : Matrix (Fin s) (Fin t) F)
    (hz : ∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val → A i j = 0) : A.rank ≤ 2 * r := by
  have h := DiazModulus.matrix_rank_le_of_zero_block (A.submatrix Fin.revPerm (Equiv.refl _)) (s - r) r
    (fun i j hi hj => hz _ _ (by simp [Fin.val_rev]; omega) hj) (Nat.sub_le s r)
  rw [Matrix.rank_submatrix] at h
  omega

end RC12_Box

open DiazModulus RC12_Box in
theorem solution {k K : Type*} [Field k] [Field K] [Algebra k K] (E : Submodule k K)
    (hE : ∀ (s t : ℕ) (M : Matrix (Fin s) (Fin t) K), (∀ i j, M i j ∈ E) → M ≠ 0 →
      ∃ (r : ℕ) (hrs : r ≤ s) (hrt : r ≤ t) (P : Matrix (Fin s) (Fin s) k)
        (Q : Matrix (Fin t) (Fin t) k), IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j = 0) ∧
        IsUnit ((P.map (algebraMap k K) * M * Q.map (algebraMap k K)).submatrix
          (Fin.castLE hrs) (Fin.castLE hrt)).det)
    {s t m : ℕ} (M : Matrix (Fin s) (Fin t) K) (hM : ∀ i j, M i j ∈ E)
    (e : Fin m → K) (he : LinearIndependent k e) (N : Fin m → Matrix (Fin s) (Fin t) k)
    (hMN : M = ∑ j, e j • (N j).map (algebraMap k K)) :
    (∑ j, (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))
        (MvPolynomial.X j)) • (N j).map (algebraMap k (FractionRing (MvPolynomial (Fin m) k)))).rank ≤
      2 * M.rank := by
  classical
  set F := FractionRing (MvPolynomial (Fin m) k)
  set S := ∑ j, (algebraMap (MvPolynomial (Fin m) k) F (MvPolynomial.X j)) • (N j).map (algebraMap k F)
    with hSdef
  -- k-freeness of e turns a vanishing entry of a conjugate of M into vanishing entries of the Nⱼ
  have hfree : ∀ (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k) a b,
      (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) a b = 0 → ∀ j, (P * N j * Q) a b = 0 := by
    intro P Q a b h
    rw [hMN, conj_entry] at h
    refine Fintype.linearIndependent_iff.1 he (fun j => (P * N j * Q) a b) ?_
    simpa [Algebra.smul_def, mul_comm] using h
  by_cases hM0 : M = 0
  · -- M = 0: every Nⱼ vanishes, so S = 0
    have hN0 : ∀ j, N j = 0 := fun j => by
      ext a b
      have := hfree 1 1 a b (by simp [hM0]) j
      simpa using this
    simp [S, hN0]
  obtain ⟨r, hrs, hrt, P, Q, hP, hQ, hz, hA⟩ := hE s t M hM hM0
  -- r ≤ rank M
  have hPK : IsUnit (P.map (algebraMap k K)).det := isUnit_det_map P hP
  have hQK : IsUnit (Q.map (algebraMap k K)).det := isUnit_det_map Q hQ
  have hr : r ≤ M.rank := by
    have h1 := Matrix.rank_submatrix_le (P.map (algebraMap k K) * M * Q.map (algebraMap k K))
      (Fin.castLE hrs) (Fin.castLE hrt)
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hA), Fintype.card_fin,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQK, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPK] at h1
    exact h1
  -- the structural matrix has the same zero block, so its rank is at most 2r
  have hPF : IsUnit (P.map (algebraMap k F)).det := isUnit_det_map P hP
  have hQF : IsUnit (Q.map (algebraMap k F)).det := isUnit_det_map Q hQ
  have hS : S.rank ≤ 2 * r := by
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQF, ← Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPF]
    refine rank_le_two_mul hrs _ fun a b ha hb => ?_
    rw [← Matrix.mul_assoc, hSdef, conj_entry]
    exact Finset.sum_eq_zero fun j _ => by rw [hfree P Q a b (hz a b ha hb) j, map_zero, mul_zero]
  omega

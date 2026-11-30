-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_5_matrix
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-29T15:21:41.229673+00:00
-- url     : https://prove2.me/submissions/123ee2eb-2c3b-4ff5-807b-8b53126963bd

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_5f.hex_c2.Thm_DiazModulus_dalag_prop_12_5_card

open Complex ComplexConjugate

/-! # DALAG Proposition 12.5, matrix form: the zero block

Let `T` be a space of `s × t` matrices over a field `k`, let `N ∈ T` have the largest rank `r` in `T`, with `k`
having more than `r` elements, and let `P`, `Q` be invertible with `P N Q = diag(1, …, 1, 0, …, 0)` (`r` ones). Then
for every `M ∈ T` the block of `P M Q` with row and column indices at least `r` is zero.

Read as linear maps `k^t → k^s`, the proposition says that `M` sends the kernel of `N` into the image of `N`. For a
column index `j ≥ r` the `j`-th column of `P N Q` is zero, so `N (Q eⱼ) = 0`, hence `M (Q eⱼ) = N y` for some `y`.
Then the `j`-th column of `P M Q` is `P N y = (P N Q)(Q⁻¹ y)`, a combination of the columns of `P N Q`; these vanish
in every row `i ≥ r`, so the entry `(P M Q)ᵢⱼ` is zero. -/

namespace RC11_P12_5m
open DiazModulus Matrix

/-- The proposition for matrices: `N v = 0` forces `M v = N y` for some `y`. -/
theorem exists_mulVec_eq_of_mulVec_eq_zero {k : Type*} [Field k] {s t : ℕ}
    (T : Submodule k (Matrix (Fin s) (Fin t) k)) {N : Matrix (Fin s) (Fin t) k} (hN : N ∈ T)
    (hmax : ∀ A ∈ T, A.rank ≤ N.rank) (hk : (N.rank : Cardinal) < Cardinal.mk k)
    {M : Matrix (Fin s) (Fin t) k} (hM : M ∈ T) {v : Fin t → k} (hv : N *ᵥ v = 0) :
    ∃ y, N *ᵥ y = M *ᵥ v := by
  have key := DiazModulus.dalag_prop_12_5_card
    (T.map (Matrix.toLin' : Matrix (Fin s) (Fin t) k ≃ₗ[k] _).toLinearMap)
    (Matrix.toLin' N) ⟨N, hN, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact hmax A hA) hk
    (Matrix.toLin' M) ⟨M, hM, rfl⟩
  obtain ⟨y, hy⟩ : M *ᵥ v ∈ LinearMap.range (Matrix.toLin' N) :=
    key ⟨v, LinearMap.mem_ker.2 (by simpa [Matrix.toLin'_apply] using hv), rfl⟩
  rw [Matrix.toLin'_apply] at hy
  exact ⟨y, hy⟩

end RC11_P12_5m

open DiazModulus RC11_P12_5m in
theorem solution {k : Type*} [Field k] {s t : ℕ}
    (T : Submodule k (Matrix (Fin s) (Fin t) k)) (N : Matrix (Fin s) (Fin t) k) (hN : N ∈ T)
    (hmax : ∀ A ∈ T, A.rank ≤ N.rank) (hk : (N.rank : Cardinal) < Cardinal.mk k) (r : ℕ)
    (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k) (hP : IsUnit P.det)
    (hQ : IsUnit Q.det)
    (hPNQ : ∀ (i : Fin s) (j : Fin t), (P * N * Q) i j = if i.val = j.val ∧ i.val < r then 1 else 0)
    (M : Matrix (Fin s) (Fin t) k) (hM : M ∈ T) :
    ∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val → (P * M * Q) i j = 0 := by
  open Matrix in
  intro i j hi hj
  set e : Fin t → k := Pi.single j 1
  have h1 : (P * N * Q) *ᵥ e = 0 := by
    ext i'
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hPNQ, Pi.zero_apply, if_neg]
    rintro ⟨h, h'⟩
    omega
  have h2 : N *ᵥ (Q *ᵥ e) = 0 := by
    have : N *ᵥ (Q *ᵥ e) = P⁻¹ *ᵥ ((P * N * Q) *ᵥ e) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
    rw [this, h1, Matrix.mulVec_zero]
  obtain ⟨y, hy⟩ := RC11_P12_5m.exists_mulVec_eq_of_mulVec_eq_zero T hN hmax hk hM h2
  have h3 : (P * M * Q) *ᵥ e = (P * N * Q) *ᵥ (Q⁻¹ *ᵥ y) := by
    calc (P * M * Q) *ᵥ e = P *ᵥ (M *ᵥ (Q *ᵥ e)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = P *ᵥ (N *ᵥ y) := by rw [hy]
      _ = (P * N * Q) *ᵥ (Q⁻¹ *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * N),
          Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
  have h4 := congrFun h3 i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h4
  rw [h4, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [hPNQ, if_neg (by omega), zero_mul]

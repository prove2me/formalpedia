-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_21_ville
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:08:29.971137+00:00
-- url     : https://prove2.me/submissions/19ac7101-5f81-4098-9115-396f16af7a92

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix
open scoped Pointwise

namespace Aux
theorem ville {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (¬ ∃ x : Fin n → ℝ, A *ᵥ x ≤ 0 ∧ 0 ≤ x ∧ x ≠ 0) ↔
      ∃ y : Fin m → ℝ, (∀ j, 0 < (y ᵥ* A) j) ∧ 0 ≤ y := by
  constructor
  · intro hno
    let K : Set (Fin m → ℝ) := (fun x => A.mulVec x) '' stdSimplex ℝ (Fin n) + Set.Ici (0 : Fin m → ℝ)
    have hKc : IsClosed K := by
      refine IsClosed.add_left_of_isCompact isClosed_Ici ?_
      exact (isCompact_stdSimplex (𝕜 := ℝ) (Fin n)).image (Matrix.mulVecLin A).continuous_of_finiteDimensional
    have hKconv : Convex ℝ K := by
      refine Convex.add ?_ (convex_Ici _)
      exact (convex_stdSimplex ℝ (Fin n)).linear_image (Matrix.mulVecLin A)
    have h0 : (0 : Fin m → ℝ) ∉ K := by
      rintro ⟨u, ⟨x, hx, rfl⟩, s, hs, h⟩
      refine hno ⟨x, ?_, hx.1, ?_⟩
      · intro i
        have h1 := congrFun h i
        have h2 : 0 ≤ s i := hs i
        simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢
        linarith
      · intro e
        have := hx.2
        simp [e] at this
    obtain ⟨f, c, hf0, hfK⟩ := geometric_hahn_banach_point_closed hKconv hKc h0
    rw [map_zero] at hf0
    set y : Fin m → ℝ := fun i => f (Pi.single i 1) with hy
    have frep : ∀ w : Fin m → ℝ, f w = ∑ i, w i * y i := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul]; rfl)
    have mem : ∀ x ∈ stdSimplex ℝ (Fin n), ∀ s : Fin m → ℝ, 0 ≤ s → A.mulVec x + s ∈ K := fun x hx s hs =>
      Set.add_mem_add ⟨x, hx, rfl⟩ hs
    have ej : ∀ j : Fin n, (Pi.single j 1 : Fin n → ℝ) ∈ stdSimplex ℝ (Fin n) := fun j => single_mem_stdSimplex ℝ j
    have col : ∀ j, f (A.mulVec (Pi.single j 1)) = (Matrix.vecMul y A) j := by
      intro j
      rw [frep, Matrix.mulVec_single_one]
      show ∑ i, A i j * y i = ∑ i, y i * A i j
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    refine ⟨y, fun j => ?_, fun i => ?_⟩
    · have h := hfK _ (mem _ (ej j) 0 le_rfl)
      rw [add_zero, col] at h
      linarith
    · by_contra hneg
      have hneg' : y i < 0 := not_le.1 hneg
      have j0 : Fin n := ⟨0, hn⟩
      set a := f (A.mulVec (Pi.single j0 1)) with ha
      set t : ℝ := (|a| + |c| + 1) / (-y i) with ht
      have t0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have h := hfK _ (mem _ (ej j0) (Pi.single i t) (by
        intro k
        rw [Pi.single_apply]
        split_ifs
        · exact t0
        · exact le_rfl))
      have e : f (Pi.single i t) = t * y i := by
        have : (Pi.single i t : Fin m → ℝ) = t • Pi.single i 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      rw [map_add, e, ← ha] at h
      have e2 : t * y i = -(|a| + |c| + 1) := by
        have : y i ≠ 0 := hneg'.ne
        rw [ht]; field_simp
      rw [e2] at h
      have h1 := le_abs_self a
      have h2 := neg_abs_le c
      linarith
  · rintro ⟨y, hy, hy0⟩ ⟨x, hAx, hx0, hxne⟩
    have h1 : 0 < Matrix.vecMul y A ⬝ᵥ x := by
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.1 hxne
      refine Finset.sum_pos' (fun k _ => mul_nonneg (hy k).le (hx0 k)) ⟨j, Finset.mem_univ _, ?_⟩
      exact mul_pos (hy j) (lt_of_le_of_ne (hx0 j) (Ne.symm hj))
    rw [← Matrix.dotProduct_mulVec] at h1
    have h2 : y ⬝ᵥ A.mulVec x ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy0 i) (hAx i))
    linarith
end Aux
end

open Matrix
namespace StengelZeroSum.Supplement

/-- **Ville's Theorem (21)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Proposition 4, eq. (21), p.9
("the Theorem (21) of Ville"): for every `A ∈ ℝ^{m×n}`,
`∄ x ∈ ℝ^n : Ax ≤ 0, x ≥ 0, x ≠ 0  ⇔  ∃ y ∈ ℝ^m : y⊤A > 0⊤, y ≥ 0`.

**Formalization Note** Vector inequalities are componentwise (p.4): `Ax ≤ 0`, `x ≥ 0`,
`y ≥ 0` are `Pi.le`; `x ≠ 0` says some component is nonzero; `y⊤A > 0⊤` is
`∀ j, 0 < (y ᵥ* A) j`. `0 < m`, `0 < n` are the standing assumption (p.4). -/
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (¬ ∃ x : Fin n → ℝ, A *ᵥ x ≤ 0 ∧ 0 ≤ x ∧ x ≠ 0) ↔
      ∃ y : Fin m → ℝ, (∀ j, 0 < (y ᵥ* A) j) ∧ 0 ≤ y  := by
  exact Aux.ville hm hn A


end StengelZeroSum.Supplement


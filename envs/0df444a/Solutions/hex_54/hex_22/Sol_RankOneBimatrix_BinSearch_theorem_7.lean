-- Prove2me | solution 1 for RankOneBimatrix.BinSearch.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-04T17:56:07.395263+00:00
-- url     : https://prove2.me/submissions/bb4a92f9-c3ea-4cc9-9e95-3c446184d47c

import Mathlib
import Definitions.hex_08.hex_ca.Def_RankOneBimatrix_BinSearch_Setting
import Theorems.hex_49.hex_f3.Thm_RankOneBimatrix_BinSearch_lemma_6

open RankOneBimatrix RankOneBimatrix.BinSearch
open Matrix

/- Theorem 7, p. 8: NE(A, C+abᵀ) = proj_{X×Y}(𝒩 ∩ H).

The proof splits into the two inclusion directions; each reduces, via
`lemma_6` (the equilibria correspondence of Lemma 6, p. 7, which holds because
on the hyperplane `x⬝ᵥ a = λ` the perturbation `vecMulVec a b` has the same
column payoff as `onesLam λ b`), to a membership in the auxiliary set
`NSetGeneral ∩ Hyperplane`. -/

namespace P2MHole01_648560dc
theorem solution {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ)
  (y : Fin n → ℝ) (hx : IsNE A (C + vecMulVec a b) x y) :
  (x, y) ∈ (fun (q : ℝ × (Fin m → ℝ) × (Fin n → ℝ)) => (q.2.1, q.2.2)) '' (NSetGeneral A C b ∩ Hyperplane a) := by
  set lam := x ⬝ᵥ a
  have hL6 := lemma_6 A C x y a b lam hx.1 hx.2.1
  have hstep1 : IsNE A (C + onesLam lam b) x y ∧ x ⬝ᵥ a = lam :=
    (hL6.1 rfl).mp hx
  have hstep2 : IsNE (A - onesLam lam b) (C + onesLam lam b) x y ∧ x ⬝ᵥ a = lam :=
    (hL6.2).mp hstep1
  use (lam, x, y)
  refine ⟨⟨hstep2.1, rfl⟩, rfl⟩
end P2MHole01_648560dc

/-- ⊆ direction of Theorem 7: an NE of `(A, C + abᵀ)` is the projection of a
point `(x⬝ᵥa, x, y)` in `𝒩 ∩ H`. -/
-- riskiest
theorem dir_ne_to_proj {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : IsNE A (C + vecMulVec a b) x y) :
    (x, y) ∈ (fun q : ℝ × (Fin m → ℝ) × (Fin n → ℝ) => (q.2.1, q.2.2)) ''
      (NSetGeneral A C b ∩ Hyperplane a) := by
  (first | exact P2MHole01_648560dc.solution A C a b x y hx | (apply P2MHole01_648560dc.solution <;> assumption))

namespace P2MHole02_402a749e
theorem solution {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (lam : ℝ)
  (x : Fin m → ℝ) (y : Fin n → ℝ) (hn : (lam, x, y) ∈ NSetGeneral A C b) (hh : (lam, x, y) ∈ Hyperplane a) :
  IsNE A (C + vecMulVec a b) x y := by
  simp only [NSetGeneral, Hyperplane, Set.mem_setOf_eq] at hn hh
  rcases hn with ⟨hx1, hy1, hrow, hcol⟩
  -- x' ⬝ᵥ (u vᵀ *ᵥ y') = (x' ⬝ᵥ u) * (v ⬝ᵥ y')
  have hR : ∀ (u x' : Fin m → ℝ) (v y' : Fin n → ℝ),
      x' ⬝ᵥ (vecMulVec u v *ᵥ y') = (x' ⬝ᵥ u) * (v ⬝ᵥ y') := by
    intro u x' v y'
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  -- the row `λ bᵀ` of `onesLam lam b` scores λ (b ⬝ᵥ y') against any mixed x'
  have hO : ∀ x' ∈ Mixed m, ∀ y' : Fin n → ℝ,
      x' ⬝ᵥ (onesLam lam b *ᵥ y') = lam * (b ⬝ᵥ y') := by
    intro x' hx' y'
    unfold onesLam
    rw [hR, smul_dotProduct, smul_eq_mul]
    have : x' ⬝ᵥ (fun _ => (1 : ℝ)) = 1 := by
      simp only [dotProduct, mul_one]
      exact hx'.2
    rw [this, one_mul]
  constructor
  · exact hx1
  · constructor
    · exact hy1
    · constructor
      -- first player: subtract λ (b ⬝ᵥ y) from both sides
      · intro x' hx'
        have := hrow x' hx'
        rw [sub_mulVec, dotProduct_sub, dotProduct_sub, hO x' hx', hO x hx1] at this
        linarith
      -- second player: the bonus term is λ (b ⬝ᵥ ·) in both games
      · intro y' hy'
        have := hcol y' hy'
        rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add, hO x hx1, hO x hx1] at this
        rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add, hR, hh, hR, hh]
        exact this
end P2MHole02_402a749e

/-- ⊇ direction of Theorem 7: projecting `(λ,x,y) ∈ 𝒩 ∩ H` gives an NE of
`(A, C + abᵀ)`. -/
theorem dir_proj_to_ne {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (lam : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hn : (lam, x, y) ∈ NSetGeneral A C b) (hh : (lam, x, y) ∈ Hyperplane a) :
    IsNE A (C + vecMulVec a b) x y := by
  (first | exact P2MHole02_402a749e.solution A C a b lam x y hn hh | (apply P2MHole02_402a749e.solution <;> assumption))

/-- Theorem 7, p. 8: rank reduction by projecting `𝒩 ∩ H`. -/
theorem solution {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    {p : (Fin m → ℝ) × (Fin n → ℝ) |
      IsNE A (C + vecMulVec a b) p.1 p.2} =
    (fun q : ℝ × (Fin m → ℝ) × (Fin n → ℝ) => (q.2.1, q.2.2)) ''
      (NSetGeneral A C b ∩ Hyperplane a) := by
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hx
    exact dir_ne_to_proj A C a b x y hx
  · intro hr
    obtain ⟨q, hn, hh, rfl⟩ := hr
    exact dir_proj_to_ne A C a b q.1 q.2.1 q.2.2
      (Set.mem_of_mem_inter_left hn) (Set.mem_of_mem_inter_right hn)

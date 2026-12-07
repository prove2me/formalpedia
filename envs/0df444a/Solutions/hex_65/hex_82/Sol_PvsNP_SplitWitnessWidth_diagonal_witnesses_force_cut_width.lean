-- Prove2me | solution 1 for PvsNP.SplitWitnessWidth.diagonal_witnesses_force_cut_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T11:15:59.382419+00:00
-- url     : https://prove2.me/submissions/c63b79a9-ef66-4d73-b6ec-7d8b8dcf99fa

import Mathlib

set_option autoImplicit false

namespace PvsNP.SplitWitnessWidth

/-- The auxiliary query can differ at every diagonal entry and be read
on both sides of the cut. Off-diagonal simultaneous vanishing still
forces at least one dimension per diagonal entry. -/
theorem split_witness_width {Index Prefix Suffix State K : Type}
    [Fintype Index] [Fintype State] [Field K]
    (left : Index → Prefix → State → K) (right : Index → Suffix → State → K)
    (offDiagonal : ∀ i j, i ≠ j → ∀ p q, ∑ s, left i p s * right j q s = 0)
    (onDiagonal : ∀ i, ∃ p q, ∑ s, left i p s * right i q s ≠ 0) :
    Fintype.card Index ≤ Fintype.card State := by
  classical
  choose pre post present using onDiagonal
  let rows : Matrix Index State K := fun i s => left i (pre i) s
  let cols : Matrix State Index K := fun s j => right j (post j) s
  let values : Index → K := fun i => ∑ s, left i (pre i) s * right i (post i) s
  have diagonal : rows * cols = Matrix.diagonal values := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ s, left i (pre i) s * right j (post j) s) = Matrix.diagonal values i j
    by_cases same : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ same]
      exact offDiagonal i j same (pre i) (post j)
  have rank : (rows * cols).rank = Fintype.card Index := by
    rw [diagonal, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun i => present i))
  rw [← rank]
  exact (Matrix.rank_mul_le_left rows cols).trans (Matrix.rank_le_card_width rows)

/-- A sum of separated coefficient programs contributes the sum of their
cut widths, here with a common state space for every term. -/
theorem split_witness_width_sum {Index Prefix Suffix Term State K : Type}
    [Fintype Index] [Fintype Term] [Fintype State] [Field K]
    (left : Term → Index → Prefix → State → K) (right : Term → Index → Suffix → State → K)
    (offDiagonal : ∀ i j, i ≠ j → ∀ p q, ∑ a, ∑ s, left a i p s * right a j q s = 0)
    (onDiagonal : ∀ i, ∃ p q, ∑ a, ∑ s, left a i p s * right a i q s ≠ 0) :
    Fintype.card Index ≤ Fintype.card Term * Fintype.card State := by
  rw [← Fintype.card_prod]
  apply split_witness_width (fun i p (s : Term × State) => left s.1 i p s.2)
    (fun i p (s : Term × State) => right s.1 i p s.2)
  · intro i j hij p q
    rw [Fintype.sum_prod_type]
    exact offDiagonal i j hij p q
  · intro i
    obtain ⟨p, q, nonzero⟩ := onDiagonal i
    refine ⟨p,q,?_⟩
    rw [Fintype.sum_prod_type]
    exact nonzero

#print axioms split_witness_width
#print axioms split_witness_width_sum

end PvsNP.SplitWitnessWidth

theorem solution {Index Prefix Suffix State K : Type}
    [Fintype Index] [Fintype State] [Field K]
    (left : Index → Prefix → State → K) (right : Index → Suffix → State → K)
    (offDiagonal : ∀ i j, i ≠ j → ∀ p q, ∑ s, left i p s * right j q s = 0)
    (onDiagonal : ∀ i, ∃ p q, ∑ s, left i p s * right i q s ≠ 0) :
    Fintype.card Index ≤ Fintype.card State := by
  exact PvsNP.SplitWitnessWidth.split_witness_width left right offDiagonal onDiagonal

#print axioms solution

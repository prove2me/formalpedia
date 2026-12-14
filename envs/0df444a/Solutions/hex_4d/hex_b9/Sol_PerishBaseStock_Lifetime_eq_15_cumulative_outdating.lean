-- Prove2me | solution 1 for PerishBaseStock.Lifetime.eq_15_cumulative_outdating
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:06.611129+00:00
-- url     : https://prove2.me/submissions/bec452c2-6860-49cd-a5b6-09788a91ad78

import Definitions.hex_46.hex_d9.Def_PerishBaseStock_Lifetime_Model
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators

open PerishBaseStock.Lifetime

/-!
# Display (15): cumulative outdating over one product lifetime

Write `x_{s,1}, …, x_{s,m}` for the cumulative inventory levels of period `s` after
ordering. The stock on hand in period `t` is followed down the diagonal
`x_{t,m}, x_{t+1,m-1}, …, x_{t+m-1,1}`: one period of the FIFO dynamics lowers the
level by at most the demand plus the outdating of that period, and whatever is left
at level `1` beyond the demand of period `t + m - 1` outdates.
-/

namespace Eq15Outdating

/-- The cumulative level `x^π_{s,j+1}` of period `s` after ordering, along the
trajectory of `π` from the empty state: coordinate `j` of the state for `j < m - 1`,
and the order-up-to level `x^π_{s,m}` for `j ≥ m - 1`. -/
private noncomputable def level {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (s j : ℕ) : ℝ :=
  if h : j < m - 1 then run π d s ⟨j, h⟩ else upTo π d s

/-- The top level is the order-up-to level `x^π_{s,m}`. -/
private lemma level_top {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath) (s : ℕ) :
    level π d s (m - 1) = upTo π d s :=
  dif_neg (lt_irrefl _)

/-- Outdating: `o_s = (x_{s,1} - D_s)^+`. -/
private lemma outdated_eq {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath) (s : ℕ) :
    outdated π d s = max (level π d s 0 - d s) 0 :=
  rfl

/-- FIFO dynamics: `x_{s+1,j} = (x_{s,j+1} - D_s - o_s)^+` for `1 ≤ j ≤ m - 1`. -/
private lemma level_succ {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath) (s : ℕ)
    {j : ℕ} (hj : j < m - 1) :
    level π d (s + 1) j = max (level π d s (j + 1) - d s - outdated π d s) 0 :=
  (dif_pos hj).trans rfl

/-- `o_s ≥ 0`. -/
private lemma outdated_nonneg {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (s : ℕ) : 0 ≤ outdated π d s := by
  rw [outdated_eq]
  exact le_max_right _ _

/-- `o_s ≥ x_{s,1} - D_s`. -/
private lemma sub_le_outdated {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (s : ℕ) : level π d s 0 - d s ≤ outdated π d s := by
  rw [outdated_eq]
  exact le_max_left _ _

/-- `x_{s+1,j} ≥ x_{s,j+1} - D_s - o_s` for `1 ≤ j ≤ m - 1`. -/
private lemma sub_le_level_succ {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (s : ℕ) {j : ℕ} (hj : j < m - 1) :
    level π d s (j + 1) - d s - outdated π d s ≤ level π d (s + 1) j := by
  rw [level_succ π d s hj]
  exact le_max_left _ _

/-- Down the diagonal: `x_{t+k,m-k} ≥ x_{t,m} - ∑_{i=t}^{t+k-1} (D_i + o_i)` for
`0 ≤ k ≤ m - 1`. -/
private lemma diagonal_bound {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (t : ℕ) :
    ∀ k : ℕ, k ≤ m - 1 →
      upTo π d t - ∑ i ∈ Finset.Ico t (t + k), ((d i : ℝ) + outdated π d i) ≤
        level π d (t + k) (m - 1 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero, Nat.sub_zero, level_top]
  | succ k ih =>
    intro hk
    have hj : m - 1 - (k + 1) < m - 1 := by omega
    have hidx : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
    -- one step of the dynamics, from level `m - k` in period `t + k`
    have hstep := sub_le_level_succ π d (t + k) hj
    rw [hidx] at hstep
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t k)]
    linarith

end Eq15Outdating

theorem solution {m : ℕ} (hm : 1 ≤ m) (π : Policy m)
    (d : CappedBaseStock.DemandPath) (t : ℕ) :
    max (upTo π d t - ∑ i ∈ Finset.Ico t (t + m), (d i : ℝ)) 0 ≤
      ∑ i ∈ Finset.Ico t (t + m), outdated π d i := by
  apply max_le
  · have hm' : t + m = t + (m - 1) + 1 := by omega
    -- the bottom of the diagonal, `k = m - 1`
    have hdiag := Eq15Outdating.diagonal_bound π d t (m - 1) le_rfl
    rw [Nat.sub_self, Finset.sum_add_distrib] at hdiag
    -- what is left at level `1` beyond the demand of period `t + m - 1` outdates
    have hlast := Eq15Outdating.sub_le_outdated π d (t + (m - 1))
    rw [hm', Finset.sum_Ico_succ_top (Nat.le_add_right t (m - 1)),
      Finset.sum_Ico_succ_top (Nat.le_add_right t (m - 1))]
    linarith
  · -- the right-hand side is a sum of non-negative terms
    exact Finset.sum_nonneg fun i _ => Eq15Outdating.outdated_nonneg π d i

-- Prove2me | solution 1 for PerishBaseStock.Lifetime.eq_19_outdating_recursion
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:58.01551+00:00
-- url     : https://prove2.me/submissions/ea956b3a-4261-41de-bdce-a46d699856c0

import Definitions.hex_46.hex_d9.Def_PerishBaseStock_Lifetime_Model
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators

open PerishBaseStock.Lifetime

/-!
# The FIFO outdating recursion (19)

The stock on hand after ordering in period `t` is followed down the vector of cumulative
levels: after `s` further periods (`1 ≤ s ≤ m - 1`) it sits at the level with remaining
lifetime `m - s` and equals the positive part of `x_{t,m}` minus the demands and the outdating
of periods `t, …, t + s - 1`. The case `s = m - 1` gives the first level of period `t + m - 1`,
and the definition of the outdated quantity then yields the recursion.
-/

/-- Nested positive parts collapse: `(a⁺ - c)⁺ = (a - c)⁺` whenever `c ≥ 0`. -/
private lemma eq19_max_sub {a c : ℝ} (hc : 0 ≤ c) :
    max (max a 0 - c) 0 = max (a - c) 0 := by
  rcases le_total a 0 with h | h
  · have h1 : max a 0 = 0 := max_eq_right h
    have h2 : max (0 - c) 0 = 0 := max_eq_right (by linarith)
    have h3 : max (a - c) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2, h3]
  · rw [max_eq_left h]

/-- An outdated quantity is a positive part, hence nonnegative. -/
private lemma eq19_outdated_nonneg {m : ℕ} (π : Policy m)
    (d : CappedBaseStock.DemandPath) (k : ℕ) : 0 ≤ outdated π d k :=
  le_max_right _ _

/-- One period of the FIFO dynamics (1), read off at a single cumulative level. -/
private lemma eq19_run_succ_apply {m : ℕ} (π : Policy m)
    (d : CappedBaseStock.DemandPath) (k : ℕ) (j : Fin (m - 1)) :
    run π d (k + 1) j =
      max (levelAbove (run π d k) (π.φ k (run π d k)) j - (d k : ℝ) - outdated π d k) 0 :=
  rfl

/-- The outdated quantity of period `k` in terms of the first cumulative level. -/
private lemma eq19_outdated_eq {m : ℕ} (π : Policy m)
    (d : CappedBaseStock.DemandPath) (k : ℕ) :
    outdated π d k =
      max (firstLevel (run π d k) (π.φ k (run π d k)) - (d k : ℝ)) 0 :=
  rfl

/-- Following the period-`t` stock: for the level index `j` with `j + s = m - 1` (the paper's
`x_{t+s, m-s}`), the level in period `t + s` is the positive part of `x_{t,m}` minus the demands
and the outdating of the periods `t, …, t + s - 1`. For `s = 0` there is no such index. -/
private lemma eq19_run_level {m : ℕ} (π : Policy m) (d : CappedBaseStock.DemandPath)
    (t : ℕ) :
    ∀ (s : ℕ) (j : Fin (m - 1)), j.val + s = m - 1 →
      run π d (t + s) j =
        max (upTo π d t - ∑ i ∈ Finset.Ico t (t + s), (d i : ℝ) -
          ∑ i ∈ Finset.Ico t (t + s), outdated π d i) 0 := by
  intro s
  induction s with
  | zero =>
    -- no index `j < m - 1` satisfies `j + 0 = m - 1`
    intro j hj
    have hlt : j.val < m - 1 := j.isLt
    omega
  | succ s ih =>
    intro j hj
    have hc : 0 ≤ (d (t + s) : ℝ) + outdated π d (t + s) :=
      add_nonneg (NNReal.coe_nonneg _) (eq19_outdated_nonneg π d (t + s))
    rw [← Nat.add_assoc, eq19_run_succ_apply,
      Finset.sum_Ico_succ_top (Nat.le_add_right t s),
      Finset.sum_Ico_succ_top (Nat.le_add_right t s)]
    unfold levelAbove
    split_ifs with h
    · -- `s ≥ 1`: the level above is a state component, covered by the induction hypothesis
      have hj' : (⟨j.val + 1, h⟩ : Fin (m - 1)).val + s = m - 1 := by
        show j.val + 1 + s = m - 1
        omega
      rw [ih ⟨j.val + 1, h⟩ hj', sub_sub, eq19_max_sub hc]
      congr 1
      ring
    · -- `s = 0`: the level above is the order-up-to level `x_{t,m}` itself
      have hs : s = 0 := by omega
      subst hs
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, zero_add]
      rfl

theorem solution {m : ℕ} (hm : 1 ≤ m) (π : Policy m)
    (d : CappedBaseStock.DemandPath) (t : ℕ) :
    outdated π d (t + m - 1) =
      max (upTo π d t - ∑ i ∈ Finset.Ico t (t + m), (d i : ℝ) -
        ∑ j ∈ Finset.Ico t (t + m - 1), outdated π d j) 0 := by
  have e1 : t + m - 1 = t + (m - 1) := by omega
  have e2 : t + m = t + (m - 1) + 1 := by omega
  rw [e1, e2, Finset.sum_Ico_succ_top (Nat.le_add_right t (m - 1)), eq19_outdated_eq]
  unfold firstLevel
  split_ifs with h
  · -- `m ≥ 2`: the first level of period `t + (m - 1)` is the tracked stock with `s = m - 1`
    have h0 : (⟨0, h⟩ : Fin (m - 1)).val + (m - 1) = m - 1 := Nat.zero_add (m - 1)
    rw [eq19_run_level π d t (m - 1) ⟨0, h⟩ h0, eq19_max_sub (NNReal.coe_nonneg _)]
    congr 1
    ring
  · -- `m = 1`: the first level is `x_{t,m}` and the claim is the definition of outdating
    have hm1 : m - 1 = 0 := by omega
    rw [hm1]
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, sub_zero]
    rfl

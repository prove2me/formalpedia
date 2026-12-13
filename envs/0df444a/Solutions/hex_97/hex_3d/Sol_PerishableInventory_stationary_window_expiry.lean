-- Prove2me | solution 1 for PerishableInventory.stationary_window_expiry
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:50.912302+00:00
-- url     : https://prove2.me/submissions/e872d7a3-6105-486a-b22b-02fdffa72ccd

import Mathlib
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Step 1 of the proof of Proposition 1 of "A 1.543 Guarantee for Base-Stock Policies in
Perishable Inventory Systems": a pathwise FIFO fact for stationary policies. The stock on hand
after ordering in period `t` that has at most `m - j` periods of life left is served oldest
first; what demand does not take from it expires within the window `t, ..., t + m - 1`. -/

/-- Every bucket of the pre-order stock of a stationary policy is nonnegative
(downward induction on the bucket index, through the dynamics). -/
lemma swe_x_nonneg_aux {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    ∀ n k : ℕ, m ≤ k + 1 + n → ∀ t ω, 0 ≤ π.x t ω k := by
  intro n
  induction n with
  | zero =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    split_ifs with hk1
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih (k + 1) (by omega) _ _) (le_max_left _ _)
      · exact ih (k + 1) (by omega) _ _
    · exact le_rfl

/-- Every bucket of the post-order stock of a stationary policy is nonnegative. -/
lemma swe_postOrder_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ)
    (ω : π.Ω) (k : ℕ) : 0 ≤ postOrder m (π.x t ω) (π.y t ω) k := by
  have hx : ∀ j, 0 ≤ π.x t ω j := fun j => swe_x_nonneg_aux π m j (by omega) t ω
  unfold postOrder
  split_ifs
  · exact add_nonneg (hx k) (le_max_left _ _)
  · exact hx k

/-- The order enters only bucket `m - 1`. -/
lemma swe_postOrder_ne (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (k : ℕ) (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp [postOrder, hk]

/-- FIFO partial sums: with nonnegative buckets and nonnegative demand, the units left in the
`K + 1` oldest buckets are `(v 0 + ⋯ + v K - d)⁺`. -/
lemma swe_fifo_sum (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (d : ℝ) (hd : 0 ≤ d) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), leftover v d i
      = max 0 ((∑ i ∈ Finset.range (K + 1), v i) - d) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, leftover]
    exact min_eq_right (max_le (hv 0) (by linarith))
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold leftover
    rw [Finset.sum_range_succ (fun j => v j) (K + 1)]
    have hvK := hv (K + 1)
    rcases le_total d (∑ i ∈ Finset.range (K + 1), v i) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_right (max_le hvK (by linarith)), zero_add]

/-- One period of the old-stock recursion: the stock of period `s` with at most `n + 1`
periods of life left, net of demand, splits into expiry at the end of period `s` and the stock
of period `s + 1` with at most `n` periods of life left. -/
lemma swe_step {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (s : ℤ) (ω : π.Ω) (n : ℕ)
    (hn : n + 1 ≤ m) (hd : 0 ≤ π.D s ω) :
    (∑ k ∈ Finset.range n, postOrder m (π.x (s + 1) ω) (π.y (s + 1) ω) k) + π.expiryAt s ω
      = max 0 ((∑ k ∈ Finset.range (n + 1), postOrder m (π.x s ω) (π.y s ω) k) - π.D s ω) := by
  rw [← swe_fifo_sum (postOrder m (π.x s ω) (π.y s ω)) (swe_postOrder_nonneg π s ω)
    (π.D s ω) hd n, Finset.sum_range_succ']
  unfold StationaryPolicy.expiryAt
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [swe_postOrder_ne m _ _ k (by omega), π.dyn s ω]
  simp only [ageStock]
  rw [if_pos (by omega)]

/-- Old stock: the post-order stock of period `t + j` with at most `m - j` periods of life
left. -/
noncomputable def sweOld {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω)
    (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m - j), postOrder m (π.x (t + j) ω) (π.y (t + j) ω) k

lemma swe_old_step {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω)
    (j : ℕ) (hj : j < m) (hd : 0 ≤ π.D (t + j) ω) :
    sweOld π t ω (j + 1) + π.expiryAt (t + j) ω = max 0 (sweOld π t ω j - π.D (t + j) ω) := by
  unfold sweOld
  have e : t + ((j + 1 : ℕ) : ℤ) = t + (j : ℤ) + 1 := by push_cast; ring
  have e2 : m - j = (m - (j + 1)) + 1 := by omega
  rw [e, e2]
  exact swe_step π (t + j) ω (m - (j + 1)) (by omega) hd

theorem solution (μ : Measure ℝ) (m : ℕ) (hm : 1 ≤ m)
    (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω) (hd : ∀ j < m, 0 ≤ π.D (t + j) ω) :
    0 ≤ π.expiryAt t ω ∧
      π.stock t ω - ∑ j ∈ Finset.range m, π.D (t + j) ω
        ≤ ∑ j ∈ Finset.range m, π.expiryAt (t + j) ω := by
  constructor
  · unfold StationaryPolicy.expiryAt leftover
    exact le_min (swe_postOrder_nonneg π t ω 0) (le_max_left _ _)
  · have key : ∀ J, J ≤ m → sweOld π t ω 0 - ∑ j ∈ Finset.range J, π.D (t + j) ω
        ≤ ∑ j ∈ Finset.range J, π.expiryAt (t + j) ω + sweOld π t ω J := by
      intro J
      induction J with
      | zero => intro _; simp
      | succ J ih =>
        intro hJ
        have h1 := ih (by omega)
        have h2 := swe_old_step π t ω J (by omega) (hd J (by omega))
        have h3 := le_max_right 0 (sweOld π t ω J - π.D (t + J) ω)
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have h0 : sweOld π t ω 0 = π.stock t ω := by
      unfold sweOld StationaryPolicy.stock
      simp
    have hm0 : sweOld π t ω m = 0 := by
      unfold sweOld
      simp
    have hk := key m le_rfl
    rw [h0, hm0] at hk
    linarith

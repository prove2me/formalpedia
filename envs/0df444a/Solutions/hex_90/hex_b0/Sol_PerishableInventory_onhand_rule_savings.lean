-- Prove2me | solution 1 for PerishableInventory.onhand_rule_savings
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T21:50:40.591323+00:00
-- url     : https://prove2.me/submissions/d4e87a4f-3edb-4733-8ad5-d6c3fc35b5f9

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Proof of `PerishableInventory.onhand_rule_savings` (Proposition 5, Steps 2 and 3, of "A 1.543 Guarantee for Base-Stock
Policies in Perishable Inventory Systems"). Fix a path with nonnegative demands.

Step 2 (pathwise). Total expiry is the packing `P_n(y)` (`fifo_expiry_eq_packing`). Packing is a
maximum over finitely many window collections. Raising the request of date `i` from `y_i` to
`r` changes it by at most `(r - T_i)⁺ - (y_i - T_i)⁺`, with
`T_i = d_{i+m-1} + max(I_i, d_i + ⋯ + d_{i+m-2})`: split an optimal collection at window `i`,
and compare with the best collection through date `i + m - 2`, which covers the on-hand units
`I_i` (`p5s_one_change`, `p5s_X_bound`). Switching the requests from `s` to the rule's requests
one date at a time gives `p5s_pack_main`. The rule's stock after ordering lies in
`[y_t, z*]` and the fixed target's is `s`, so `p5s_path` compares the two costs pathwise.

Expectations. Freezing the demands of a period (`p5s_freezeHS`) or of a lifetime window
(`p5s_freezeT`), independent of `𝓕_t`, turns the compensating terms into `g(Y_t)`, `g(s)` and
`w ψ(I_t, r)`, `ψ(x, r) = E(r - T_x)⁺`, so each period saves at least `E γ(I_t)`
(`p5s_period`, `p5s_period2`).

Step 3. If `d_u + ⋯ + d_{u+m-2} ≥ z*`, all stock present after ordering on date `u` is gone by
date `u + m - 2`, so `I_{u+m} = (Y_{u+m-1} - d_{u+m-1})⁺ ≥ (s - d_{u+m-1})⁺` (`p5s_reset`). This
event is in `𝓕_{u+m-1}` and has probability `q_reset`, so `E γ(I_{u+m}) ≥ q_reset E γ((s - D)⁺)`
(`p5s_step3`). Divide by `n` and pass to the limsup (`p5s_key`, `p5s_limsup`). -/

/-! ## Pathwise FIFO facts -/

lemma p5s_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma p5s_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (p5s_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact p5s_preInv_nonneg m d y t k

lemma p5s_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (p5s_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma p5s_fifo_sum (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (d : ℝ) (hd : 0 ≤ d) (K : ℕ) :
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

lemma p5s_postOrder_ne (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (k : ℕ) (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp [postOrder, hk]

/-- One period of the old-stock recursion. -/
lemma p5s_step (m : ℕ) (d y : ℕ → ℝ) (s n : ℕ) (hn : n + 1 ≤ m) (hd : 0 ≤ d s) :
    (∑ k ∈ Finset.range n, postInv m d y (s + 1) k) + expiry m d y s
      = max 0 ((∑ k ∈ Finset.range (n + 1), postInv m d y s k) - d s) := by
  rw [← p5s_fifo_sum (postInv m d y s) (p5s_postInv_nonneg m d y s) (d s) hd n,
    Finset.sum_range_succ']
  unfold expiry
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  show postOrder m (preInv m d y (s + 1)) (y (s + 1)) k
    = leftover (postOrder m (preInv m d y s) (y s)) (d s) (k + 1)
  rw [p5s_postOrder_ne m _ _ k (by omega)]
  simp only [preInv, ageStock, if_pos (show k + 1 < m by omega)]

/-- Old stock: the post-order stock of period `t + j` in the `L - j` oldest buckets. -/
noncomputable def p5s_old (m L : ℕ) (d y : ℕ → ℝ) (t j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (L - j), postInv m d y (t + j) k

lemma p5s_old_step (m L : ℕ) (hL : L ≤ m) (d y : ℕ → ℝ) (t j : ℕ) (hj : j < L)
    (hd : 0 ≤ d (t + j)) :
    p5s_old m L d y t (j + 1) + expiry m d y (t + j)
      = max 0 (p5s_old m L d y t j - d (t + j)) := by
  unfold p5s_old
  have e1 : t + (j + 1) = t + j + 1 := by ring
  have e2 : L - j = (L - (j + 1)) + 1 := by omega
  rw [e1, e2]
  exact p5s_step m d y (t + j) (L - (j + 1)) (by omega) hd

/-- Window bound: the stock in the `L` oldest buckets, less `L` days of demand, expires. -/
lemma p5s_window (m L : ℕ) (hL : L ≤ m) (d y : ℕ → ℝ) (t : ℕ) (hd : ∀ j < L, 0 ≤ d (t + j)) :
    ∑ k ∈ Finset.range L, postInv m d y t k - ∑ j ∈ Finset.range L, d (t + j)
      ≤ ∑ j ∈ Finset.range L, expiry m d y (t + j) := by
  have key : ∀ J, J ≤ L → p5s_old m L d y t 0 - ∑ j ∈ Finset.range J, d (t + j)
      ≤ ∑ j ∈ Finset.range J, expiry m d y (t + j) + p5s_old m L d y t J := by
    intro J
    induction J with
    | zero => intro _; simp
    | succ J ih =>
      intro hJ
      have h1 := ih (by omega)
      have h2 := p5s_old_step m L hL d y t J (by omega) (hd J (by omega))
      have h3 := le_max_right 0 (p5s_old m L d y t J - d (t + J))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h0 : p5s_old m L d y t 0 = ∑ k ∈ Finset.range L, postInv m d y t k := by
    unfold p5s_old
    simp
  have hm0 : p5s_old m L d y t L = 0 := by
    unfold p5s_old
    simp
  have hk := key L le_rfl
  rw [h0, hm0] at hk
  linarith

/-- Old stock shrinks: `old_j ≤ (old_0 - d_t - ⋯ - d_{t+j-1})⁺`. -/
lemma p5s_old_le (m L : ℕ) (hL : L ≤ m) (d y : ℕ → ℝ) (t : ℕ) (hd : ∀ j < L, 0 ≤ d (t + j)) :
    ∀ J, J ≤ L → p5s_old m L d y t J
      ≤ max 0 (p5s_old m L d y t 0 - ∑ j ∈ Finset.range J, d (t + j)) := by
  intro J
  induction J with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, sub_zero]; exact le_max_right _ _
  | succ J ih =>
    intro hJ
    have h1 := ih (by omega)
    have h2 := p5s_old_step m L hL d y t J (by omega) (hd J (by omega))
    have hE := p5s_expiry_nonneg m d y (t + J)
    have hdJ := hd J (by omega)
    rw [Finset.sum_range_succ]
    have h4 : p5s_old m L d y t (J + 1) ≤ max 0 (p5s_old m L d y t J - d (t + J)) := by linarith
    refine h4.trans (max_le (le_max_left _ _) ?_)
    rcases le_total 0 (p5s_old m L d y t 0 - ∑ j ∈ Finset.range J, d (t + j)) with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (by linarith)

/-- The youngest bucket is empty before ordering. -/
lemma p5s_preInv_last (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) : preInv m d y t (m - 1) = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [preInv, ageStock]
    rw [if_neg (by omega)]

/-- On-hand inventory equals the `m - 1` oldest post-order buckets. -/
lemma p5s_onhand_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (m - 1), postInv m d y t k = ∑ k ∈ Finset.range m, preInv m d y t k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, show m' + 1 - 1 = m' by omega,
    show preInv (m' + 1) d y t m' = 0 from by
      have := p5s_preInv_last (m' + 1) hm d y t; rwa [show m' + 1 - 1 = m' by omega] at this,
    add_zero]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have := Finset.mem_range.1 hk
  exact p5s_postOrder_ne (m' + 1) _ _ k (by omega)

lemma p5s_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma p5s_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

/-- Stock after ordering is `max I_t y_t`. -/
lemma p5s_stock_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
  p5s_sum_postOrder m hm _ _

/-- With targets at most `z`, the on-hand inventory stays at most `z`. -/
lemma p5s_onhand_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y t k ≤ max 0 z := by
  induction t with
  | zero => simp [preInv]
  | succ t ih =>
    simp only [preInv]
    refine (p5s_sum_age m hm _ (fun k => p5s_postInv_nonneg m d y t k) (d t)).trans ?_
    show ∑ k ∈ Finset.range m, postOrder m (preInv m d y t) (y t) k ≤ max 0 z
    rw [p5s_sum_postOrder m hm]
    exact max_le ih ((hy t).trans (le_max_right _ _))

/-! ## Packing as a finite maximum -/

lemma p5s_wc_finite (m n : ℕ) (hm : 1 ≤ m) : (windowCollections m n).Finite := by
  apply Set.Finite.subset ((Finset.range n).powerset.finite_toSet)
  intro J hJ
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  have := hJ.1 i hi
  exact Finset.mem_range.2 (by omega)

lemma p5s_val_finite (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Finite := by
  have e : {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}
      = (fun J => ∑ i ∈ J, windowSurplus m d y i) '' windowCollections m n := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨J, hJ, rfl⟩; exact ⟨J, hJ, rfl⟩
    · rintro ⟨J, hJ, rfl⟩; exact ⟨J, hJ, rfl⟩
  rw [e]
  exact (p5s_wc_finite m n hm).image _

lemma p5s_pack_ge (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, windowSurplus m d y i ≤ packing m n d y :=
  le_csSup (p5s_val_finite m n hm d y).bddAbove ⟨J, hJ, rfl⟩

lemma p5s_pack_attained (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∃ J ∈ windowCollections m n, packing m n d y = ∑ i ∈ J, windowSurplus m d y i := by
  have hne : {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  exact hne.csSup_mem (p5s_val_finite m n hm d y)

lemma p5s_pack_congr (m n : ℕ) (hm : 1 ≤ m) (d y y' : ℕ → ℝ) (hyy : ∀ j < n, y j = y' j) :
    packing m n d y = packing m n d y' := by
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨J, hJ, Finset.sum_congr rfl (fun i hi => ?_)⟩
    unfold windowSurplus
    rw [hyy i (by have := hJ.1 i hi; omega)]
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨J, hJ, Finset.sum_congr rfl (fun i hi => ?_)⟩
    unfold windowSurplus
    rw [hyy i (by have := hJ.1 i hi; omega)]

/-- Raising the request of date `i` from `y i` to `r`: the total expiry grows by at most
`(r - (Z_i + X))⁺ - (y i - (Z_i + X))⁺` when `X` units are certain to expire by date `i + m - 2`. -/
lemma p5s_one_change (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (i : ℕ) (r X : ℝ) (hr : y i ≤ r)
    (hP : packing m i d y + X ≤ packing m (i + m - 1) d y) :
    packing m n d (Function.update y i r) - packing m n d y
      ≤ max 0 (r - (∑ j ∈ Finset.range m, d (i + j) + X))
        - max 0 (y i - (∑ j ∈ Finset.range m, d (i + j) + X)) := by
  set Z := ∑ j ∈ Finset.range m, d (i + j) with hZ
  have hmono : max 0 (y i - (Z + X)) ≤ max 0 (r - (Z + X)) :=
    max_le_max le_rfl (by linarith)
  obtain ⟨J, hJ, hPJ⟩ := p5s_pack_attained m n hm d (Function.update y i r)
  have hws : ∀ j, j ≠ i → windowSurplus m d (Function.update y i r) j = windowSurplus m d y j := by
    intro j hj
    unfold windowSurplus
    rw [Function.update_of_ne hj]
  by_cases hi : i ∈ J
  · -- split `J` into the windows before `i`, the window `i`, and the windows after it
    set A := (J.erase i).filter (fun j => j < i) with hA
    set B := (J.erase i).filter (fun j => ¬ j < i) with hB
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ J, f j = f i + (∑ j ∈ A, f j + ∑ j ∈ B, f j) := by
      intro f
      rw [← Finset.add_sum_erase J f hi, Finset.sum_filter_add_sum_filter_not]
    have hAi : ∀ a ∈ A, a + m ≤ i := by
      intro a ha
      rw [hA, Finset.mem_filter, Finset.mem_erase] at ha
      exact hJ.2 a ha.1.2 i hi ha.2
    have hBi : ∀ b ∈ B, i + m ≤ b := by
      intro b hb
      rw [hB, Finset.mem_filter, Finset.mem_erase] at hb
      exact hJ.2 i hi b hb.1.2 (lt_of_le_of_ne (not_lt.1 hb.2) (Ne.symm hb.1.1))
    have hAJ : A ⊆ J := fun a ha => (Finset.mem_erase.1 (Finset.mem_filter.1 ha).1).2
    have hBJ : B ⊆ J := fun b hb => (Finset.mem_erase.1 (Finset.mem_filter.1 hb).1).2
    have hAne : ∀ a ∈ A, a ≠ i := fun a ha => (Finset.mem_erase.1 (Finset.mem_filter.1 ha).1).1
    have hBne : ∀ b ∈ B, b ≠ i := fun b hb => (Finset.mem_erase.1 (Finset.mem_filter.1 hb).1).1
    have hin : i + m ≤ n := hJ.1 i hi
    -- the value under the raised request
    have hval : packing m n d (Function.update y i r)
        = (r - Z) + (∑ j ∈ A, windowSurplus m d y j + ∑ j ∈ B, windowSurplus m d y j) := by
      rw [hPJ, hsplit, Finset.sum_congr rfl (fun j hj => hws j (hAne j hj)),
        Finset.sum_congr rfl (fun j hj => hws j (hBne j hj))]
      unfold windowSurplus
      rw [Function.update_self]
    -- candidate 1: the same windows under the old request
    have hc1 : (y i - Z) + (∑ j ∈ A, windowSurplus m d y j + ∑ j ∈ B, windowSurplus m d y j)
        ≤ packing m n d y := by
      have := p5s_pack_ge m n hm d y J hJ
      rw [hsplit] at this
      unfold windowSurplus at this ⊢
      exact this
    -- candidate 2: best windows through date `i + m - 2`, then the windows `B`
    obtain ⟨A', hA', hPA'⟩ := p5s_pack_attained m (i + m - 1) hm d y
    have hA'i : ∀ a ∈ A', a + m ≤ i + m - 1 := fun a ha => hA'.1 a ha
    have hdisj : Disjoint A' B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have h1 := hA'i a ha
      have h2 := hBi a hb
      omega
    have hwc : A' ∪ B ∈ windowCollections m n := by
      refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
      · rcases Finset.mem_union.1 hk with hk | hk
        · have := hA'i k hk; omega
        · exact hJ.1 k (hBJ hk)
      · rcases Finset.mem_union.1 hk with hk | hk <;> rcases Finset.mem_union.1 hk' with hk' | hk'
        · exact hA'.2 k hk k' hk' hkk
        · have := hA'i k hk; have := hBi k' hk'; omega
        · have := hBi k hk; have := hA'i k' hk'; omega
        · exact hJ.2 k (hBJ hk) k' (hBJ hk') hkk
    have hc2 : packing m (i + m - 1) d y + ∑ j ∈ B, windowSurplus m d y j ≤ packing m n d y := by
      have := p5s_pack_ge m n hm d y (A' ∪ B) hwc
      rw [Finset.sum_union hdisj, ← hPA'] at this
      exact this
    have hAwc : A ∈ windowCollections m i :=
      ⟨hAi, fun a ha a' ha' haa => hJ.2 a (hAJ ha) a' (hAJ ha') haa⟩
    have hc3 := p5s_pack_ge m i hm d y A hAwc
    rw [hval]
    rcases le_total X (y i - Z) with hb | hb
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left (by linarith : y i - (Z + X) ≤ 0)]
      have := le_max_right 0 (r - (Z + X))
      linarith
  · have hsum : ∑ j ∈ J, windowSurplus m d (Function.update y i r) j
        = ∑ j ∈ J, windowSurplus m d y j :=
      Finset.sum_congr rfl (fun j hj => hws j (fun h => hi (h ▸ hj)))
    have := p5s_pack_ge m n hm d y J hJ
    rw [hPJ, hsum]
    linarith

/-! ## The pathwise expiry comparison (Step 2) -/

/-- The demand quantity `T_i = d_{i+m-1} + max(I_i, d_i + ⋯ + d_{i+m-2})`. -/
noncomputable def p5s_T (m : ℕ) (d y : ℕ → ℝ) (i : ℕ) : ℝ :=
  d (i + (m - 1)) + max (∑ k ∈ Finset.range m, preInv m d y i k)
    (∑ j ∈ Finset.range (m - 1), d (i + j))

lemma p5s_preInv_congr (m : ℕ) (d y y' : ℕ → ℝ) (t : ℕ) (h : ∀ j < t, y j = y' j) :
    preInv m d y t = preInv m d y' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih (fun j hj => h j (by omega)), h t (by omega)]

lemma p5s_T_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (i : ℕ) :
    p5s_T m d y i = ∑ j ∈ Finset.range m, d (i + j)
      + max 0 (∑ k ∈ Finset.range m, preInv m d y i k - ∑ j ∈ Finset.range (m - 1), d (i + j)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold p5s_T
  rw [Finset.sum_range_succ (fun j => d (i + j)) m', show m' + 1 - 1 = m' by omega]
  rcases le_total (∑ k ∈ Finset.range (m' + 1), preInv (m' + 1) d y i k)
    (∑ j ∈ Finset.range m', d (i + j)) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Expiry over dates `i, …, i + m - 2` covers the on-hand inventory less demand. -/
lemma p5s_X_bound (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (hy : ∀ t, 0 ≤ y t)
    (i : ℕ) :
    packing m i d y + max 0 (∑ k ∈ Finset.range m, preInv m d y i k
        - ∑ j ∈ Finset.range (m - 1), d (i + j))
      ≤ packing m (i + m - 1) d y := by
  rw [← fifo_expiry_eq_packing m hm d y hd hy i,
    ← fifo_expiry_eq_packing m hm d y hd hy (i + m - 1),
    show i + m - 1 = i + (m - 1) by omega, Finset.sum_range_add]
  have hw := p5s_window m (m - 1) (by omega) d y i (fun j _ => hd _)
  rw [p5s_onhand_eq m hm] at hw
  have hE : 0 ≤ ∑ j ∈ Finset.range (m - 1), expiry m d y (i + j) :=
    Finset.sum_nonneg (fun j _ => p5s_expiry_nonneg m d y _)
  have := max_le hE hw
  linarith

/-- Pathwise Step 2: switching all requests from `s` to the rule's requests `y ≥ s` raises total
expiry by at most `∑_i [(y_i - T_i)⁺ - (s - T_i)⁺]`. -/
lemma p5s_pack_main (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ)
    (hs : 0 ≤ s) (hy : ∀ t, s ≤ y t) :
    packing m n d y + ∑ i ∈ Finset.range n, max 0 (s - p5s_T m d y i)
      ≤ packing m n d (fun _ => s) + ∑ i ∈ Finset.range n, max 0 (y i - p5s_T m d y i) := by
  set yy : ℕ → ℕ → ℝ := fun i j => if j < i then y j else s with hyy
  have hyy0 : ∀ i j, 0 ≤ yy i j := by
    intro i j
    simp only [hyy]
    split_ifs
    · exact hs.trans (hy j)
    · exact hs
  have h0 : packing m n d (yy 0) = packing m n d (fun _ => s) := by
    congr 1
  have hn : packing m n d (yy n) = packing m n d y :=
    p5s_pack_congr m n hm d _ _ (fun j hj => by simp only [hyy]; rw [if_pos hj])
  have hstep : ∀ i, packing m n d (yy (i + 1)) - packing m n d (yy i)
      ≤ max 0 (y i - p5s_T m d y i) - max 0 (s - p5s_T m d y i) := by
    intro i
    have hupd : yy (i + 1) = Function.update (yy i) i (y i) := by
      funext j
      rw [Function.update_apply]
      simp only [hyy]
      by_cases hji : j = i
      · subst hji; simp
      · rw [if_neg hji]
        by_cases hj : j < i
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]
    have hyi : yy i i = s := by simp [hyy]
    have hpre : preInv m d (yy i) i = preInv m d y i :=
      p5s_preInv_congr m d _ _ i (fun j hj => by simp only [hyy]; rw [if_pos hj])
    have hX := p5s_X_bound m hm d (yy i) hd (hyy0 i) i
    rw [hpre] at hX
    have h1 := p5s_one_change m n hm d (yy i) i (y i) _ (by rw [hyi]; exact hy i) hX
    rw [← hupd, hyi, ← p5s_T_eq m hm d y i] at h1
    exact h1
  have htel := Finset.sum_range_sub (fun i => packing m n d (yy i)) n
  rw [hn, h0] at htel
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => hstep i)
  rw [htel, Finset.sum_sub_distrib] at hsum
  linarith

/-! ## The rule's dynamics -/

lemma p5s_pre_eq (m : ℕ) (rule : ℝ → ℝ) (d : ℕ → ℝ) (t : ℕ) :
    preInv m d (onHandTarget m rule d) t = onHandState m rule d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv, onHandState]
    rw [ih]
    rfl

lemma p5s_target_eq (m : ℕ) (rule : ℝ → ℝ) (d : ℕ → ℝ) (t : ℕ) :
    onHandTarget m rule d t
      = rule (∑ k ∈ Finset.range m, preInv m d (onHandTarget m rule d) t k) := by
  rw [p5s_pre_eq]
  rfl

lemma p5s_target_mem (m : ℕ) (rule : ℝ → ℝ) (s z : ℝ)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc s z) (d : ℕ → ℝ) (t : ℕ) :
    onHandTarget m rule d t ∈ Set.Icc s z := by
  rw [p5s_target_eq]
  exact hrule _ (Finset.sum_nonneg (fun k _ => p5s_preInv_nonneg m d _ t k))

/-- Under a fixed target `s ≥ 0`, the stock after ordering is exactly `s`. -/
lemma p5s_stock_fixed (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    stockAfterOrder m d (fun _ => s) t = s := by
  rw [p5s_stock_eq m hm]
  have := p5s_onhand_le m hm d (fun _ => s) s (fun _ => le_rfl) t
  rw [max_eq_right hs] at this
  exact max_eq_right this

/-- Under targets in `[s, z]`, the stock after ordering lies in `[y_t, z]`. -/
lemma p5s_stock_bounds (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hy : ∀ t, y t ≤ z) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ z := by
  rw [p5s_stock_eq m hm]
  have := p5s_onhand_le m hm d y z hy t
  rw [max_eq_right hz] at this
  exact ⟨le_max_right _ _, max_le this (hy t)⟩

/-- Reset (Step 3): if the demands of dates `t, …, t + m - 2` reach `z ≥ Y_t`, then the
on-hand inventory on date `t + m` is `(Y_{t+m-1} - d_{t+m-1})⁺`. -/
lemma p5s_reset (m : ℕ) (hm : 2 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) (z : ℝ)
    (hY : stockAfterOrder m d y t ≤ z) (hz : z ≤ ∑ j ∈ Finset.range (m - 1), d (t + j)) :
    ∑ k ∈ Finset.range m, preInv m d y (t + m) k
      = max 0 (stockAfterOrder m d y (t + (m - 1)) - d (t + (m - 1))) := by
  have hold := p5s_old_le m m le_rfl d y t (fun j _ => hd _) (m - 1) (by omega)
  have h0 : p5s_old m m d y t 0 = stockAfterOrder m d y t := by
    unfold p5s_old stockAfterOrder
    simp
  have h1 : p5s_old m m d y t (m - 1) = postInv m d y (t + (m - 1)) 0 := by
    unfold p5s_old
    rw [show m - (m - 1) = 1 by omega]
    simp
  rw [h0, h1] at hold
  have hv0 : postInv m d y (t + (m - 1)) 0 = 0 :=
    le_antisymm (hold.trans (max_le le_rfl (by linarith)))
      (p5s_postInv_nonneg m d y _ 0)
  have hE : expiry m d y (t + (m - 1)) = 0 := by
    unfold expiry leftover
    rw [hv0]
    exact min_eq_left (le_max_left _ _)
  have hs := p5s_step m d y (t + (m - 1)) (m - 1) (by omega) (hd _)
  rw [hE, add_zero, show m - 1 + 1 = m by omega, show t + (m - 1) + 1 = t + m by omega,
    p5s_onhand_eq m (by omega)] at hs
  rw [hs]
  rfl

/-- Pathwise cost comparison: rule versus fixed target, with the compensating terms. -/
lemma p5s_path (m n : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hw : 0 ≤ w)
    (rule : ℝ → ℝ) (s z : ℝ) (hs : 0 ≤ s) (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc s z)
    (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) :
    ∑ t ∈ Finset.range n, periodCost m h p w d (onHandTarget m rule d) t
      + ∑ t ∈ Finset.range n, (w * max 0 (s - p5s_T m d (onHandTarget m rule d) t)
          + (h * max 0 (s - d t) + p * max 0 (d t - s)))
    ≤ ∑ t ∈ Finset.range n, periodCost m h p w d (fun _ => s) t
      + ∑ t ∈ Finset.range n, (w * max 0 (onHandTarget m rule d t
            - p5s_T m d (onHandTarget m rule d) t)
          + (h * max 0 (stockAfterOrder m d (onHandTarget m rule d) t - d t)
            + p * max 0 (d t - stockAfterOrder m d (onHandTarget m rule d) t))) := by
  set y := onHandTarget m rule d with hydef
  have hy : ∀ t, s ≤ y t ∧ y t ≤ z := fun t => p5s_target_mem m rule s z hrule d t
  have hy0 : ∀ t, 0 ≤ y t := fun t => hs.trans (hy t).1
  have hcost : ∀ yy : ℕ → ℝ, (∀ t, 0 ≤ yy t) →
      ∑ t ∈ Finset.range n, periodCost m h p w d yy t
        = ∑ t ∈ Finset.range n, (h * max 0 (stockAfterOrder m d yy t - d t)
            + p * max 0 (d t - stockAfterOrder m d yy t)) + w * packing m n d yy := by
    intro yy hyy
    unfold periodCost
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, fifo_expiry_eq_packing m hm d yy hd hyy n]
  rw [hcost y hy0, hcost (fun _ => s) (fun _ => hs)]
  simp only [p5s_stock_fixed m hm d s hs]
  have hpk := p5s_pack_main m n hm d y hd s hs (fun t => (hy t).1)
  have hpkw := mul_le_mul_of_nonneg_left hpk hw
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpkw ⊢
  rw [mul_add, mul_add] at hpkw
  linarith

/-! ## Demand environments: nonnegativity, blocks, independence of future demands -/

lemma p5s_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma p5s_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (p5s_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

theorem p5s_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

theorem p5s_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (p5s_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L`. -/
lemma p5s_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  p5s_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

theorem p5s_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (A B C : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep (C ⊔ A) B P := by
  set p1 : Set (Set Ω) :=
    {u | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ u = a ∩ c} with hp1_def
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a1, c1, ha1, hc1, rfl⟩ _ ⟨a2, c2, ha2, hc2, rfl⟩ _
    refine ⟨a1 ∩ a2, c1 ∩ c2, ha1.inter ha2, hc1.inter hc2, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : C ⊔ A = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun c hc => ?_) (fun a ha => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter ((le_sup_right : A ≤ C ⊔ A) a ha)
        ((le_sup_left : C ≤ C ⊔ A) c hc)
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hab : MeasurableSet[A ⊔ B] (a ∩ b) :=
    MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  have h1 := (Indep_iff _ _ _).1 hCAB c (a ∩ b) hc hab
  have h2 := (Indep_iff _ _ _).1 hCAB c a hc ((le_sup_left : A ≤ A ⊔ B) a ha)
  have h3 := (Indep_iff _ _ _).1 hAB a b ha hb
  calc P (a ∩ c ∩ b) = P (c ∩ (a ∩ b)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = P c * P (a ∩ b) := h1
    _ = P c * (P a * P b) := by rw [h3]
    _ = P (c ∩ a) * P b := by rw [h2, mul_assoc]
    _ = P (a ∩ c) * P b := by rw [Set.inter_comm]

/-- The σ-algebra of the demands `D_k, ..., D_{k+n-1}`. -/
@[instance_reducible]
noncomputable def p5s_G {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : MeasurableSpace S.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (S.D (k + i)) inferInstance

lemma p5s_G_meas {μ : Measure ℝ} (S : DemandEnv μ) (k n i : ℕ) (hi : i < n) :
    Measurable[p5s_G S k n] (S.D (k + i)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (S.D (k + j)) inferInstance) i (Finset.mem_range.2 hi))

lemma p5s_G_le_F {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : p5s_G S k n ≤ S.𝓕 (k + n) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (S.meas _).comap_le.trans (S.𝓕.mono (by omega))

lemma p5s_G_le {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : p5s_G S k n ≤ S.mΩ :=
  (p5s_G_le_F S k n).trans (S.𝓕.le _)

/-- Future demands are independent of the past: `σ(D_k, ..., D_{k+n-1}) ⊥ 𝓕_k`. -/
lemma p5s_G_indep {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) :
    Indep (p5s_G S k n) (S.𝓕 k) S.P := by
  induction n with
  | zero =>
    have e : p5s_G S k 0 = ⊥ := by simp [p5s_G]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : p5s_G S k (n + 1) =
        MeasurableSpace.comap (S.D (k + n)) inferInstance ⊔ p5s_G S k n := by
      simp only [p5s_G, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hB : S.𝓕 k ≤ S.𝓕 (k + n) := S.𝓕.mono (by omega)
    refine p5s_indep_sup _ _ _ (p5s_G_le S k n) (S.𝓕.le _) (p5s_D_meas S _).comap_le ih ?_
    exact indep_of_indep_of_le_right (S.indep _) (sup_le (p5s_G_le_F S k n) hB)

/-- Freezing: if `X ⊥ V`, then `E F(X, V) = E ∫ F(X, v) dP_V(v)`. -/
lemma p5s_freeze {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → β} (hX : Measurable X)
    (hV : Measurable V) (hind : IndepFun X V P) (F : α × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

/-! ## Measurability of the dynamics -/

lemma p5s_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma p5s_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma p5s_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (p5s_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (p5s_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma p5s_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (p5s_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma p5s_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i]
      (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => p5s_postOrder_meas m k)).comp
    ((p5s_preInv_meas T π m i).prodMk (π.adapted i))

lemma p5s_I_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i]
      (fun ω => ∑ k ∈ Finset.range m, preInv m (fun k => T.D k ω) (fun k => π.y k ω) i k) :=
  Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp (p5s_preInv_meas T π m i))

/-- The state of the on-hand rule is adapted. -/
lemma p5s_state_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hrm : Measurable rule) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => onHandState m rule (fun i => S.D i ω) t) := by
  induction t with
  | zero => simp only [onHandState]; exact measurable_const
  | succ t ih =>
    simp only [onHandState]
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => onHandState m rule (fun i => S.D i ω) t) :=
      ih.mono (S.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[S.𝓕 (t + 1)] (fun ω =>
        rule (∑ k ∈ Finset.range m, onHandState m rule (fun i => S.D i ω) t k)) :=
      hrm.comp (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp h1))
    exact (p5s_age_meas m).comp (h1.prodMk (h2.prodMk (S.meas t)))

/-- The on-hand rule as an admissible policy. -/
noncomputable def p5s_pol {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hrm : Measurable rule) : Policy S where
  y := fun t ω => onHandTarget m rule (fun i => S.D i ω) t
  adapted := fun t => hrm.comp (Finset.measurable_sum _
    (fun k _ => (measurable_pi_apply k).comp (p5s_state_meas S m rule hrm t)))

/-! ## The one-period cost `g` -/

lemma p5s_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

/-- Left subgradient of `g` at `s`. -/
lemma p5s_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iio s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x < s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio s from hx),
        max_eq_left (by linarith [not_lt.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_lt.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((p5s_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (p5s_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (p5s_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (p5s_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma p5s_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- `g` is nonincreasing below the newsvendor target. -/
lemma p5s_mis_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y y' : ℝ) (hyy : y ≤ y')
    (hy' : y' ≤ nvTarget μ h p) : mismatch μ h p y' ≤ mismatch μ h p y := by
  have h1 := p5s_g_left μ hint h p hh.le hp.le y' y
  have h2 : (μ (Set.Iio y')).toReal ≤ (μ (Set.Iio (nvTarget μ h p))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hy'))
  have h3 := p5s_Iio_le μ hμ h p hh hp
  have h4 : (p + h) * (μ (Set.Iio y')).toReal - p ≤ 0 := by
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : (0 : ℝ) ≤ p + h)
    linarith
  have h5 := mul_nonneg_of_nonpos_of_nonpos (by linarith : y - y' ≤ 0) h4
  linarith

lemma p5s_mis_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (y : ℝ) :
    0 ≤ mismatch μ h p y :=
  integral_nonneg (fun _ => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _)))

/-- `(y - Z)⁺` is integrable when `Z ≥ 0` almost surely. -/
lemma p5s_int_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (y : ℝ) :
    Integrable (fun ω => max 0 (y - Z ω)) P := by
  refine Integrable.of_bound (measurable_const.max (measurable_const.sub hZ)).aestronglyMeasurable
    |y| ?_
  filter_upwards [hZ0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (by linarith [le_abs_self y])

/-! ## Freezing the demands of a period or of a lifetime window -/

/-- `E[h (Y - D_t)⁺ + p (D_t - Y)⁺] = E g(Y)` for `𝓕_t`-measurable `Y`. -/
lemma p5s_freezeHS (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (h p : ℝ)
    (hh : 0 ≤ h) (hp : 0 ≤ p) (S : DemandEnv μ) (t : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 t] Y) :
    ∫⁻ ω, ENNReal.ofReal (h * max 0 (Y ω - S.D t ω) + p * max 0 (S.D t ω - Y ω)) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (Y ω)) ∂S.P := by
  have hYm : Measurable Y := hY.mono (S.𝓕.le t) le_rfl
  have hind : IndepFun Y (S.D t) S.P := by
    have h1 : Indep (MeasurableSpace.comap (S.D t) inferInstance)
        (MeasurableSpace.comap Y inferInstance) S.P :=
      indep_of_indep_of_le_right (S.indep t) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := p5s_freeze hYm (p5s_D_meas S t) hind _ hF
  rw [S.law t] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (p5s_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh (le_max_left _ _))
        (mul_nonneg hp (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]

/-- Extension of a block `v : Fin m → ℝ` by zeros. -/
noncomputable def p5s_ext (m : ℕ) (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  if h : k < m then v ⟨k, h⟩ else 0

lemma p5s_ext_meas (m k : ℕ) : Measurable (fun v : Fin m → ℝ => p5s_ext m v k) := by
  by_cases h : k < m
  · simp only [p5s_ext, dif_pos h]; exact measurable_pi_apply _
  · simp only [p5s_ext, dif_neg h]; exact measurable_const

lemma p5s_ext_apply {Ω : Type*} (D : ℕ → Ω → ℝ) (m t k : ℕ) (hk : k < m) (ω : Ω) :
    p5s_ext m (fun j : Fin m => D (t + j) ω) k = D (t + k) ω := by
  simp only [p5s_ext, dif_pos hk]

/-- `T(x, v) = v_{m-1} + max x (v_0 + ⋯ + v_{m-2})` on a block of `m` demands. -/
noncomputable def p5s_TT (m : ℕ) (x : ℝ) (v : Fin m → ℝ) : ℝ :=
  p5s_ext m v (m - 1) + max x (∑ j ∈ Finset.range (m - 1), p5s_ext m v j)

lemma p5s_TT_meas (m : ℕ) : Measurable (fun z : ℝ × (Fin m → ℝ) => p5s_TT m z.1 z.2) := by
  unfold p5s_TT
  exact ((p5s_ext_meas m (m - 1)).comp measurable_snd).add (measurable_fst.max
    (Finset.measurable_sum _ (fun j _ => (p5s_ext_meas m j).comp measurable_snd)))

lemma p5s_TT_block {Ω : Type*} (D : ℕ → Ω → ℝ) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) (x : ℝ) (ω : Ω) :
    p5s_TT m x (fun j : Fin m => D (t + j) ω)
      = D (t + (m - 1)) ω + max x (∑ j ∈ Finset.range (m - 1), D (t + j) ω) := by
  unfold p5s_TT
  rw [p5s_ext_apply D m t (m - 1) (by omega)]
  congr 2
  exact Finset.sum_congr rfl
    (fun j hj => p5s_ext_apply D m t j (by have := Finset.mem_range.1 hj; omega) ω)

/-- Freezing the window demands `D_t, …, D_{t+m-1}` given `𝓕_t`-measurable `(x, r)`:
`E w (r - T_t)⁺ = E w ψ(x, r)` with `ψ(x, r) = E (r - T_x)⁺`. -/
lemma p5s_freezeT (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (t : ℕ) (X : S.Ω → ℝ × ℝ)
    (hX : Measurable[S.𝓕 t] X) :
    ∫⁻ ω, ENNReal.ofReal (w * max 0 ((X ω).2 - (S.D (t + (m - 1)) ω
        + max (X ω).1 (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (w * ∫ ω', max 0 ((X ω).2 - (S.D (m - 1) ω'
        + max (X ω).1 (∑ j ∈ Finset.range (m - 1), S.D j ω'))) ∂S.P) ∂S.P := by
  have hV : Measurable[p5s_G S t m] (fun ω (j : Fin m) => S.D (t + j) ω) := by
    let _ := p5s_G S t m
    exact measurable_pi_lambda _ (fun j => p5s_G_meas S t m j j.isLt)
  have hVm : Measurable (fun ω (j : Fin m) => S.D (t + j) ω) := hV.mono (p5s_G_le S t m) le_rfl
  have hXm : Measurable X := hX.mono (S.𝓕.le t) le_rfl
  have hind : IndepFun X (fun ω (j : Fin m) => S.D (t + j) ω) S.P := by
    have h1 : Indep (MeasurableSpace.comap (fun ω (j : Fin m) => S.D (t + j) ω) inferInstance)
        (MeasurableSpace.comap X inferInstance) S.P :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right (p5s_G_indep S t m) hX.comap_le)
        hV.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : (ℝ × ℝ) × (Fin m → ℝ) =>
      ENNReal.ofReal (w * max 0 (z.1.2 - p5s_TT m z.1.1 z.2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
      (measurable_fst.snd.sub ((p5s_TT_meas m).comp (measurable_fst.fst.prodMk measurable_snd)))))
  have hfr := p5s_freeze hXm hVm hind _ hF
  rw [p5s_law_block S t m] at hfr
  have hV0 : Measurable (fun ω' (j : Fin m) => S.D (0 + j) ω') :=
    measurable_pi_lambda _ (fun j => p5s_D_meas S _)
  have hinner : ∀ x r : ℝ, ∫⁻ v, ENNReal.ofReal (w * max 0 (r - p5s_TT m x v))
      ∂(Measure.pi fun _ : Fin m => μ)
      = ENNReal.ofReal (w * ∫ ω', max 0 (r - (S.D (m - 1) ω'
        + max x (∑ j ∈ Finset.range (m - 1), S.D j ω'))) ∂S.P) := by
    intro x r
    have hFx : Measurable (fun v : Fin m → ℝ => ENNReal.ofReal (w * max 0 (r - p5s_TT m x v))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
        (measurable_const.sub ((p5s_TT_meas m).comp (measurable_const.prodMk measurable_id)))))
    have hZ : Measurable (fun ω' => S.D (m - 1) ω'
        + max x (∑ j ∈ Finset.range (m - 1), S.D j ω')) :=
      (p5s_D_meas S _).add (measurable_const.max
        (Finset.measurable_sum _ (fun j _ => p5s_D_meas S j)))
    have hZ0 : ∀ᵐ ω' ∂S.P, 0 ≤ S.D (m - 1) ω' + max x (∑ j ∈ Finset.range (m - 1), S.D j ω') := by
      filter_upwards [p5s_demand_nonneg hμ S] with ω' hω'
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (m - 1)) => hω' j)
      linarith [hω' (m - 1), le_max_right x (∑ j ∈ Finset.range (m - 1), S.D j ω')]
    have hint' : Integrable (fun ω' => w * max 0 (r - (S.D (m - 1) ω'
        + max x (∑ j ∈ Finset.range (m - 1), S.D j ω')))) S.P :=
      (p5s_int_pos S.P _ hZ hZ0 r).const_mul w
    have hnn : 0 ≤ᵐ[S.P] (fun ω' => w * max 0 (r - (S.D (m - 1) ω'
        + max x (∑ j ∈ Finset.range (m - 1), S.D j ω')))) :=
      Eventually.of_forall (fun ω' => mul_nonneg hw (le_max_left _ _))
    rw [← p5s_law_block S 0 m, lintegral_map hFx hV0, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint' hnn]
    congr 1
    funext ω'
    rw [p5s_TT_block (fun k ω => S.D k ω) m hm 0 x ω']
    simp only [zero_add]
  simp only at hfr
  have hL : ∀ ω, ENNReal.ofReal (w * max 0 ((X ω).2 - (S.D (t + (m - 1)) ω
        + max (X ω).1 (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω))))
      = ENNReal.ofReal (w * max 0 ((X ω).2 - p5s_TT m (X ω).1 (fun j : Fin m => S.D (t + j) ω))) := by
    intro ω
    rw [p5s_TT_block (fun k ω => S.D k ω) m hm t (X ω).1 ω]
  simp_rw [hL]
  rw [hfr]
  simp_rw [hinner]

/-! ## The rule on a demand environment -/

/-- On-hand inventory of the rule on date `t`. -/
noncomputable def p5s_I {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ) (t : ℕ)
    (ω : S.Ω) : ℝ :=
  ∑ k ∈ Finset.range m, preInv m (fun i => S.D i ω) (onHandTarget m rule (fun i => S.D i ω)) t k

/-- Stock after ordering under the rule on date `t`. -/
noncomputable def p5s_Ys {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ) (t : ℕ)
    (ω : S.Ω) : ℝ :=
  stockAfterOrder m (fun i => S.D i ω) (onHandTarget m rule (fun i => S.D i ω)) t

/-- `ψ(x, r) = E (r - T_x)⁺`. -/
noncomputable def p5s_psi {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (x r : ℝ) : ℝ :=
  ∫ ω', max 0 (r - (S.D (m - 1) ω' + max x (∑ j ∈ Finset.range (m - 1), S.D j ω'))) ∂S.P

lemma p5s_psi_nonneg {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (x r : ℝ) : 0 ≤ p5s_psi S m x r :=
  integral_nonneg (fun _ => le_max_left _ _)

lemma p5s_I_meas' {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hrm : Measurable rule) (t : ℕ) : Measurable[S.𝓕 t] (p5s_I S m rule t) :=
  p5s_I_meas S (p5s_pol S m rule hrm) m t

lemma p5s_Ys_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hrm : Measurable rule) (t : ℕ) : Measurable[S.𝓕 t] (p5s_Ys S m rule t) :=
  p5s_Y_meas S (p5s_pol S m rule hrm) m t

lemma p5s_y_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hrm : Measurable rule) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => onHandTarget m rule (fun i => S.D i ω) t) :=
  (p5s_pol S m rule hrm).adapted t

/-! ## Step 3: a run of high demand resets the on-hand inventory -/

lemma p5s_block_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (L u : ℕ)
    (z : ℝ) :
    S.P {ω | z ≤ ∑ j ∈ Finset.range L, S.D (u + j) ω}
      = S.P {ω | z ≤ ∑ j ∈ Finset.range L, S.D j ω} := by
  have hB : MeasurableSet {v : Fin L → ℝ | z ≤ ∑ j, v j} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))
  have hW : ∀ k, Measurable (fun ω (j : Fin L) => S.D (k + j) ω) :=
    fun k => measurable_pi_lambda _ (fun j => p5s_D_meas S _)
  have e : ∀ k, {ω | z ≤ ∑ j ∈ Finset.range L, S.D (k + j) ω}
      = (fun ω (j : Fin L) => S.D (k + j) ω) ⁻¹' {v | z ≤ ∑ j, v j} := by
    intro k
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun j => S.D (k + j) ω) L]
  have e0 : {ω | z ≤ ∑ j ∈ Finset.range L, S.D j ω}
      = {ω | z ≤ ∑ j ∈ Finset.range L, S.D (0 + j) ω} := by
    simp only [zero_add]
  rw [e0, e u, e 0, ← Measure.map_apply (hW u) hB, ← Measure.map_apply (hW 0) hB,
    p5s_law_block, p5s_law_block]

/-- Step 3: on date `u + m`, `E γ(I) ≥ q_reset E γ((s - D)⁺)`. -/
lemma p5s_step3 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (m : ℕ) (hm : 2 ≤ m) (S : DemandEnv μ) (s z : ℝ) (hz : 0 ≤ z)
    (rule : ℝ → ℝ) (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc s z)
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x) (hγmono : MonotoneOn γ (Set.Ici 0)) (u : ℕ) :
    ENNReal.ofReal ((S.P {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
        ∫ y, γ (max 0 (s - y)) ∂μ)
      ≤ ∫⁻ ω, ENNReal.ofReal (γ (p5s_I S m rule (u + m) ω)) ∂S.P := by
  set k := u + (m - 1) with hk
  set A := {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D (u + j) ω} with hA
  set f : ℝ → ℝ := fun x => γ (max 0 (s - x)) with hf
  have hγ' : Monotone (fun x => γ (max 0 x)) := by
    intro a b hab
    exact hγmono (Set.mem_Ici.2 (le_max_left 0 a)) (Set.mem_Ici.2 (le_max_left 0 b))
      (max_le_max le_rfl hab)
  have hfm : Measurable f := hγ'.measurable.comp (measurable_const.sub measurable_id)
  have hf0 : ∀ x, 0 ≤ f x := fun x => hγ0 _ (le_max_left _ _)
  have hAk : MeasurableSet[S.𝓕 k] A := by
    have hsum : Measurable[S.𝓕 k] (fun ω => ∑ j ∈ Finset.range (m - 1), S.D (u + j) ω) :=
      Finset.measurable_sum _ (fun j hj => (S.meas (u + j)).mono
        (S.𝓕.mono (by have := Finset.mem_range.1 hj; omega)) le_rfl)
    have e : A = (fun ω => ∑ j ∈ Finset.range (m - 1), S.D (u + j) ω) ⁻¹' Set.Ici z := by
      ext ω
      simp [hA]
    rw [e]
    exact hsum measurableSet_Ici
  have hA' : MeasurableSet A := S.𝓕.le k _ hAk
  -- pointwise: on `A` the on-hand inventory is at least `(s - D_k)⁺`
  have hpt : ∀ᵐ ω ∂S.P, A.indicator (fun ω => ENNReal.ofReal (f (S.D k ω))) ω
      ≤ ENNReal.ofReal (γ (p5s_I S m rule (u + m) ω)) := by
    filter_upwards [p5s_demand_nonneg hμ S] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      apply ENNReal.ofReal_le_ofReal
      have hyb : ∀ t, s ≤ onHandTarget m rule (fun i => S.D i ω) t ∧
          onHandTarget m rule (fun i => S.D i ω) t ≤ z :=
        fun t => p5s_target_mem m rule s z hrule _ t
      have hYu := (p5s_stock_bounds m (by omega) (fun i => S.D i ω)
        (onHandTarget m rule (fun i => S.D i ω)) z hz (fun t => (hyb t).2) u).2
      have hres := p5s_reset m hm (fun i => S.D i ω) (onHandTarget m rule (fun i => S.D i ω)) hω
        u z hYu hωA
      have hYk := (p5s_stock_bounds m (by omega) (fun i => S.D i ω)
        (onHandTarget m rule (fun i => S.D i ω)) z hz (fun t => (hyb t).2) (u + (m - 1))).1
      have hI : max 0 (s - S.D k ω) ≤ p5s_I S m rule (u + m) ω := by
        show max 0 (s - S.D k ω) ≤ ∑ k ∈ Finset.range m, preInv m (fun i => S.D i ω)
          (onHandTarget m rule (fun i => S.D i ω)) (u + m) k
        rw [hres]
        exact max_le_max le_rfl (by linarith [(hyb (u + (m - 1))).1])
      exact hγmono (Set.mem_Ici.2 (le_max_left _ _)) (Set.mem_Ici.2 ((le_max_left _ _).trans hI))
        hI
    · rw [Set.indicator_of_notMem hωA]
      exact zero_le
  -- independence of `A ∈ 𝓕_k` and `D_k`
  have hprod : ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (S.D k ω))) ω ∂S.P
      = (∫⁻ ω, ENNReal.ofReal (f (S.D k ω)) ∂S.P) * S.P A := by
    have hFm : Measurable[MeasurableSpace.comap (S.D k) inferInstance]
        (fun ω => ENNReal.ofReal (f (S.D k ω))) :=
      (ENNReal.measurable_ofReal.comp hfm).comp (comap_measurable (S.D k))
    have hGm : Measurable[S.𝓕 k] (A.indicator (fun _ => (1 : ℝ≥0∞))) :=
      (measurable_const : Measurable[S.𝓕 k] (fun _ : S.Ω => (1 : ℝ≥0∞))).indicator hAk
    have := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (p5s_D_meas S k).comap_le (S.𝓕.le k) (S.indep k) hFm hGm
    rw [lintegral_indicator_const hA', one_mul] at this
    rw [← this]
    congr 1
    funext ω
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  have hlaw : ∫⁻ ω, ENNReal.ofReal (f (S.D k ω)) ∂S.P = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    have := lintegral_map (μ := S.P) (ENNReal.measurable_ofReal.comp hfm) (p5s_D_meas S k)
    rw [S.law k] at this
    exact this.symm
  have hE : ENNReal.ofReal (∫ y, f y ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    by_cases hI : Integrable f μ
    · rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hf0)]
    · rw [integral_undef hI, ENNReal.ofReal_zero]
      exact zero_le
  have hPA : S.P A = S.P {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω} :=
    p5s_block_prob S (m - 1) u z
  calc ENNReal.ofReal ((S.P {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
        ∫ y, γ (max 0 (s - y)) ∂μ)
      = S.P A * ENNReal.ofReal (∫ y, f y ∂μ) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
          hPA]
    _ ≤ S.P A * ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by gcongr
    _ = ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (S.D k ω))) ω ∂S.P := by
        rw [hprod, hlaw, mul_comm]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (γ (p5s_I S m rule (u + m) ω)) ∂S.P := lintegral_mono_ae hpt

/-! ## One period: holding, shortage and expiry charges in expectation -/

lemma p5s_score_eq {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w x r : ℝ) :
    onHandScore S m h p w x r = mismatch μ h p r + w * p5s_psi S m x r := rfl

/-- The rule's side of one period: `E[w (y_t - T_t)⁺ + HS_t] + G ≤ E w ψ(I_t, s) + g(s)` when
`G ≤ E γ(I_t)`. -/
lemma p5s_period (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs : s ∈ Set.Icc 0 (nvTarget μ h p))
    (rule : ℝ → ℝ) (hrm : Measurable rule)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc s (nvTarget μ h p))
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x)
    (hγle : ∀ x, 0 ≤ x → γ x ≤ onHandScore S m h p w x s - onHandScore S m h p w x (rule x))
    (t : ℕ) (G : ℝ≥0∞) (hG : G ≤ ∫⁻ ω, ENNReal.ofReal (γ (p5s_I S m rule t ω)) ∂S.P) :
    ∫⁻ ω, ENNReal.ofReal (w * max 0 (onHandTarget m rule (fun i => S.D i ω) t
          - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
            (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))
        + (h * max 0 (p5s_Ys S m rule t ω - S.D t ω)
          + p * max 0 (S.D t ω - p5s_Ys S m rule t ω))) ∂S.P + G
      ≤ ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s) ∂S.P
        + ENNReal.ofReal (mismatch μ h p s) := by
  set z := nvTarget μ h p with hz
  have hz0 : 0 ≤ z := hs.1.trans hs.2
  have hIm := p5s_I_meas' S m rule hrm t
  have hym := p5s_y_meas S m rule hrm t
  have hYm := p5s_Ys_meas S m rule hrm t
  have hDm : Measurable (fun ω => ENNReal.ofReal (w * max 0 (onHandTarget m rule
      (fun i => S.D i ω) t - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
        (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω))))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
      ((hym.mono (S.𝓕.le t) le_rfl).sub ((p5s_D_meas S _).add ((hIm.mono (S.𝓕.le t) le_rfl).max
        (Finset.measurable_sum _ (fun j _ => p5s_D_meas S _)))))))
  have hsplit : ∫⁻ ω, ENNReal.ofReal (w * max 0 (onHandTarget m rule (fun i => S.D i ω) t
          - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
            (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))
        + (h * max 0 (p5s_Ys S m rule t ω - S.D t ω)
          + p * max 0 (S.D t ω - p5s_Ys S m rule t ω))) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (w * max 0 (onHandTarget m rule (fun i => S.D i ω) t
          - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
            (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))) ∂S.P
        + ∫⁻ ω, ENNReal.ofReal (h * max 0 (p5s_Ys S m rule t ω - S.D t ω)
          + p * max 0 (S.D t ω - p5s_Ys S m rule t ω)) ∂S.P := by
    rw [← lintegral_add_left hDm]
    congr 1
    funext ω
    exact ENNReal.ofReal_add (mul_nonneg hw (le_max_left _ _))
      (add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _)))
  have hD : ∫⁻ ω, ENNReal.ofReal (w * max 0 (onHandTarget m rule (fun i => S.D i ω) t
          - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
            (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω)
          (onHandTarget m rule (fun i => S.D i ω) t)) ∂S.P :=
    p5s_freezeT μ hμ S m (by omega) w hw t
      (fun ω => (p5s_I S m rule t ω, onHandTarget m rule (fun i => S.D i ω) t)) (hIm.prodMk hym)
  have hB := p5s_freezeHS μ hint h p hh.le hp.le S t (p5s_Ys S m rule t) hYm
  have hpt : ∀ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω)
        (onHandTarget m rule (fun i => S.D i ω) t))
      + ENNReal.ofReal (mismatch μ h p (p5s_Ys S m rule t ω))
      + ENNReal.ofReal (γ (p5s_I S m rule t ω))
      ≤ ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s)
        + ENNReal.ofReal (mismatch μ h p s) := by
    intro ω
    have hI0 : 0 ≤ p5s_I S m rule t ω :=
      Finset.sum_nonneg (fun k _ => p5s_preInv_nonneg m _ _ t k)
    have hyr : onHandTarget m rule (fun i => S.D i ω) t = rule (p5s_I S m rule t ω) :=
      p5s_target_eq m rule _ t
    have hyb : ∀ t', s ≤ onHandTarget m rule (fun i => S.D i ω) t' ∧
        onHandTarget m rule (fun i => S.D i ω) t' ≤ z :=
      fun t' => p5s_target_mem m rule s z hrule _ t'
    have hYb := p5s_stock_bounds m (by omega) (fun i => S.D i ω)
      (onHandTarget m rule (fun i => S.D i ω)) z hz0 (fun t' => (hyb t').2) t
    have hgY : mismatch μ h p (p5s_Ys S m rule t ω)
        ≤ mismatch μ h p (onHandTarget m rule (fun i => S.D i ω) t) :=
      p5s_mis_anti μ hμ hint h p hh hp _ _ hYb.1 hYb.2
    have hγI := hγle _ hI0
    rw [p5s_score_eq, p5s_score_eq, ← hyr] at hγI
    have a1 := mul_nonneg hw (p5s_psi_nonneg S m (p5s_I S m rule t ω)
      (onHandTarget m rule (fun i => S.D i ω) t))
    have a2 := p5s_mis_nonneg μ h p hh.le hp.le (p5s_Ys S m rule t ω)
    have a3 := hγ0 _ hI0
    have a4 := mul_nonneg hw (p5s_psi_nonneg S m (p5s_I S m rule t ω) s)
    have a5 := p5s_mis_nonneg μ h p hh.le hp.le s
    rw [← ENNReal.ofReal_add a1 a2, ← ENNReal.ofReal_add (add_nonneg a1 a2) a3,
      ← ENNReal.ofReal_add a4 a5]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ = ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω)
          (onHandTarget m rule (fun i => S.D i ω) t)) ∂S.P
        + ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (p5s_Ys S m rule t ω)) ∂S.P + G := by
        rw [hsplit, hD, hB]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω)
          (onHandTarget m rule (fun i => S.D i ω) t)) ∂S.P
        + ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (p5s_Ys S m rule t ω)) ∂S.P
        + ∫⁻ ω, ENNReal.ofReal (γ (p5s_I S m rule t ω)) ∂S.P := by gcongr
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω)
          (onHandTarget m rule (fun i => S.D i ω) t))
        + ENNReal.ofReal (mismatch μ h p (p5s_Ys S m rule t ω))
        + ENNReal.ofReal (γ (p5s_I S m rule t ω))) ∂S.P :=
        (add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s)
        + ENNReal.ofReal (mismatch μ h p s)) ∂S.P := lintegral_mono hpt
    _ = ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s) ∂S.P
        + ENNReal.ofReal (mismatch μ h p s) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The fixed target's side of one period, and finiteness. -/
lemma p5s_period2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs0 : 0 ≤ s)
    (rule : ℝ → ℝ) (hrm : Measurable rule) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s) ∂S.P
        + ENNReal.ofReal (mismatch μ h p s)
      ≤ ∫⁻ ω, ENNReal.ofReal (w * max 0 (s - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
            (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))
          + (h * max 0 (s - S.D t ω) + p * max 0 (S.D t ω - s))) ∂S.P
    ∧ ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s) ∂S.P
        + ENNReal.ofReal (mismatch μ h p s) ≠ ∞ := by
  have hIm := p5s_I_meas' S m rule hrm t
  have hC : ∫⁻ ω, ENNReal.ofReal (w * max 0 (s - (S.D (t + (m - 1)) ω
        + max (p5s_I S m rule t ω) (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) s) ∂S.P :=
    p5s_freezeT μ hμ S m (by omega) w hw t (fun ω => (p5s_I S m rule t ω, s))
      (hIm.prodMk measurable_const)
  have hA := p5s_freezeHS μ hint h p hh.le hp.le S t (fun _ => s) measurable_const
  rw [lintegral_const, measure_univ, mul_one] at hA
  constructor
  · rw [← hC, ← hA]
    refine (le_lintegral_add _ _).trans (le_of_eq ?_)
    congr 1
    funext ω
    exact (ENNReal.ofReal_add (mul_nonneg hw (le_max_left _ _))
      (add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _)))).symm
  · rw [← hC]
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := w * s)) ?_
    calc ∫⁻ ω, ENNReal.ofReal (w * max 0 (s - (S.D (t + (m - 1)) ω
          + max (p5s_I S m rule t ω) (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))) ∂S.P
        ≤ ∫⁻ _ω, ENNReal.ofReal (w * s) ∂S.P := by
          apply lintegral_mono_ae
          filter_upwards [p5s_demand_nonneg hμ S] with ω hω
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hw
          have hI0 : 0 ≤ p5s_I S m rule t ω :=
            Finset.sum_nonneg (fun k _ => p5s_preInv_nonneg m _ _ t k)
          have := hω (t + (m - 1))
          have := le_max_left (p5s_I S m rule t ω) (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)
          exact max_le hs0 (by linarith)
      _ = ENNReal.ofReal (w * s) := by rw [lintegral_const, measure_univ, mul_one]

/-! ## Summing over periods -/

lemma p5s_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, f i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

lemma p5s_ofReal_sums (n : ℕ) (a b c d : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hc : ∀ t, 0 ≤ c t) (hd : ∀ t, 0 ≤ d t)
    (hle : ∑ t ∈ Finset.range n, a t + ∑ t ∈ Finset.range n, b t
      ≤ ∑ t ∈ Finset.range n, c t + ∑ t ∈ Finset.range n, d t) :
    ∑ t ∈ Finset.range n, ENNReal.ofReal (a t) + ∑ t ∈ Finset.range n, ENNReal.ofReal (b t)
      ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (c t) + ∑ t ∈ Finset.range n, ENNReal.ofReal (d t) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => ha t),
    ← ENNReal.ofReal_sum_of_nonneg (fun t _ => hb t),
    ← ENNReal.ofReal_sum_of_nonneg (fun t _ => hc t),
    ← ENNReal.ofReal_sum_of_nonneg (fun t _ => hd t),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => ha t) (Finset.sum_nonneg fun t _ => hb t),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hc t) (Finset.sum_nonneg fun t _ => hd t)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Steps 2 and 3 over a horizon of `n` periods. -/
lemma p5s_key (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (rule : ℝ → ℝ) (hrm : Measurable rule)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc sStar (nvTarget μ h p))
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x) (hγmono : MonotoneOn γ (Set.Ici 0))
    (hγle : ∀ x, 0 ≤ x →
      γ x ≤ onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x)) (n : ℕ) :
    ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
      + ∑ t ∈ Finset.range n, (if m ≤ t then ENNReal.ofReal
          ((S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
            ∫ y, γ (max 0 (sStar - y)) ∂μ) else 0)
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun _ => sStar) t) ∂S.P := by
  set z := nvTarget μ h p with hz
  have hz0 : 0 ≤ z := hs.1.trans hs.2
  have hs0 : 0 ≤ sStar := hs.1
  set c := ENNReal.ofReal ((S.P {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
    ∫ y, γ (max 0 (sStar - y)) ∂μ) with hc
  set CA : ℕ → S.Ω → ℝ := fun t ω => w * max 0 (sStar - (S.D (t + (m - 1)) ω
      + max (p5s_I S m rule t ω) (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))
    + (h * max 0 (sStar - S.D t ω) + p * max 0 (S.D t ω - sStar)) with hCA
  set DB : ℕ → S.Ω → ℝ := fun t ω => w * max 0 (onHandTarget m rule (fun i => S.D i ω) t
      - (S.D (t + (m - 1)) ω + max (p5s_I S m rule t ω)
        (∑ j ∈ Finset.range (m - 1), S.D (t + j) ω)))
    + (h * max 0 (p5s_Ys S m rule t ω - S.D t ω)
      + p * max 0 (S.D t ω - p5s_Ys S m rule t ω)) with hDB
  set M : ℕ → ℝ≥0∞ := fun t =>
    ∫⁻ ω, ENNReal.ofReal (w * p5s_psi S m (p5s_I S m rule t ω) sStar) ∂S.P
      + ENNReal.ofReal (mismatch μ h p sStar) with hM
  set G : ℕ → ℝ≥0∞ := fun t => if m ≤ t then c else 0 with hG
  -- pathwise comparison
  have hpath : ∀ᵐ ω ∂S.P,
      ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t)
        + ∑ t ∈ Finset.range n, ENNReal.ofReal (CA t ω)
      ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun _ => sStar) t)
        + ∑ t ∈ Finset.range n, ENNReal.ofReal (DB t ω) := by
    filter_upwards [p5s_demand_nonneg hμ S] with ω hω
    have hreal := p5s_path m n (by omega) h p w hw rule sStar z hs0 hrule (fun i => S.D i ω) hω
    have hc0 : ∀ yy : ℕ → ℝ, ∀ t, 0 ≤ periodCost m h p w (fun k => S.D k ω) yy t :=
      fun yy t => add_nonneg (add_nonneg (mul_nonneg hh.le (le_max_left _ _))
        (mul_nonneg hp.le (le_max_left _ _))) (mul_nonneg hw (p5s_expiry_nonneg m _ _ t))
    have h2 : ∀ a b c : ℝ, 0 ≤ w * max 0 a + (h * max 0 b + p * max 0 c) := fun a b c =>
      add_nonneg (mul_nonneg hw (le_max_left _ _))
        (add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _)))
    exact p5s_ofReal_sums n _ _ _ _ (hc0 _) (fun t => h2 _ _ _) (hc0 _) (fun t => h2 _ _ _) hreal
  -- measurability of the rule's charges
  have hDBm : ∀ t, Measurable (fun ω => ENNReal.ofReal (DB t ω)) := by
    intro t
    have hIm := (p5s_I_meas' S m rule hrm t).mono (S.𝓕.le t) le_rfl
    have hym := (p5s_y_meas S m rule hrm t).mono (S.𝓕.le t) le_rfl
    have hYm := (p5s_Ys_meas S m rule hrm t).mono (S.𝓕.le t) le_rfl
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (hym.sub ((p5s_D_meas S _).add (hIm.max
        (Finset.measurable_sum _ (fun j _ => p5s_D_meas S _))))))).add
      ((measurable_const.mul (measurable_const.max (hYm.sub (p5s_D_meas S t)))).add
        (measurable_const.mul (measurable_const.max ((p5s_D_meas S t).sub hYm)))))
  -- integrate the pathwise comparison
  have hint2 : ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (CA t ω) ∂S.P
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun _ => sStar) t) ∂S.P
        + ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (DB t ω) ∂S.P := by
    calc _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (CA t ω) ∂S.P :=
          add_le_add le_rfl (p5s_sum_lintegral_le S.P _ n)
      _ ≤ _ := le_lintegral_add _ _
      _ ≤ _ := lintegral_mono_ae hpath
      _ = _ := lintegral_add_right _ (Finset.measurable_sum _ (fun t _ => hDBm t))
      _ = _ := by rw [lintegral_finsetSum _ (fun t _ => hDBm t)]
  -- one period at a time
  have hper : ∀ t, ∫⁻ ω, ENNReal.ofReal (DB t ω) ∂S.P + G t ≤ M t := by
    intro t
    refine p5s_period μ hμ hint m hm h p w hh hp hw S sStar hs rule hrm hrule γ hγ0 hγle t (G t) ?_
    by_cases hmt : m ≤ t
    · simp only [hG, if_pos hmt]
      have := p5s_step3 μ hμ m hm S sStar z hz0 rule hrule γ hγ0 hγmono (t - m)
      rwa [Nat.sub_add_cancel hmt] at this
    · simp only [hG, if_neg hmt]
      exact zero_le
  have hper2 : ∀ t, M t ≤ ∫⁻ ω, ENNReal.ofReal (CA t ω) ∂S.P ∧ M t ≠ ∞ := fun t =>
    p5s_period2 μ hμ hint m hm h p w hh hp hw S sStar hs0 rule hrm t
  -- cancel the rule's charges
  have hQ : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (DB t ω) ∂S.P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑ t ∈ Finset.range n, M t) ?_ ?_
    · exact ENNReal.sum_ne_top.2 (fun t _ => (hper2 t).2)
    · exact Finset.sum_le_sum (fun t _ => le_trans le_self_add (hper t))
  refine ENNReal.le_of_add_le_add_right hQ ?_
  calc _ = ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + ∑ t ∈ Finset.range n, (∫⁻ ω, ENNReal.ofReal (DB t ω) ∂S.P + G t) := by
        rw [Finset.sum_add_distrib, add_assoc, add_comm (∑ t ∈ Finset.range n, G t)]
    _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (CA t ω) ∂S.P := by
        gcongr with t
        exact (hper t).trans (hper2 t).1
    _ ≤ _ := hint2

/-- `limsup n⁻¹ a_n + c ≤ limsup n⁻¹ b_n` when `a_n + n c ≤ b_n + m c`. -/
lemma p5s_limsup (a b : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞) (m : ℕ)
    (hkey : ∀ n, a n + (n : ℝ≥0∞) * c ≤ b n + (m : ℝ≥0∞) * c) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * a n) atTop + c
      ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * b n) atTop := by
  have hlim0 : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * c)) atTop (nhds 0) := by
    have := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hc) :
        (0 : ℝ≥0∞) ≠ 0 ∨ (m : ℝ≥0∞) * c ≠ ∞)
    rwa [zero_mul] at this
  calc limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * a n) atTop + c
      = limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * a n + c) atTop :=
        (limsup_add_const atTop (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * a n) c (by isBoundedDefault)
          (by isBoundedDefault)).symm
    _ ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * b n + (n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * c)) atTop := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hnt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
        have h1 : (n : ℝ≥0∞)⁻¹ * (a n + (n : ℝ≥0∞) * c)
            ≤ (n : ℝ≥0∞)⁻¹ * (b n + (m : ℝ≥0∞) * c) := by
          gcongr (n : ℝ≥0∞)⁻¹ * ?_
          exact hkey n
        rw [mul_add, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul] at h1
        exact h1
    _ = limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * b n) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero hlim0 _

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (rule : ℝ → ℝ) (hrm : Measurable rule)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc sStar (nvTarget μ h p))
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x) (hγmono : MonotoneOn γ (Set.Ici 0))
    (hγle : ∀ x, 0 ≤ x →
      γ x ≤ onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x)) :
    avgCost S m h p w (fun t ω => onHandTarget m rule (fun i => S.D i ω) t)
      + ENNReal.ofReal ((S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
          ∫ y, γ (max 0 (sStar - y)) ∂μ)
      ≤ avgCost S m h p w (fun _ _ => sStar) := by
  unfold avgCost
  refine p5s_limsup _ _ _ ENNReal.ofReal_ne_top m (fun n => ?_)
  have hk := p5s_key μ hμ hint m hm h p w hh hp hw S sStar hs rule hrm hrule γ hγ0 hγmono hγle n
  set c := ENNReal.ofReal ((S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
    ∫ y, γ (max 0 (sStar - y)) ∂μ) with hc
  have hG : (n : ℝ≥0∞) * c
      ≤ ∑ t ∈ Finset.range n, (if m ≤ t then c else 0) + (m : ℝ≥0∞) * c := by
    have h1 : ∑ t ∈ Finset.Ico m n, (if m ≤ t then c else 0)
        ≤ ∑ t ∈ Finset.range n, (if m ≤ t then c else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        rw [Finset.mem_Ico] at ht
        exact Finset.mem_range.2 ht.2
      · intro _ _ _
        exact zero_le
    have h2 : ∑ t ∈ Finset.Ico m n, (if m ≤ t then c else 0) = ((n - m : ℕ) : ℝ≥0∞) * c := by
      rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_Ico.1 ht).1), Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul]
    have h3 : (n : ℝ≥0∞) ≤ ((n - m : ℕ) : ℝ≥0∞) + (m : ℝ≥0∞) := by
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : n ≤ n - m + m)
    calc (n : ℝ≥0∞) * c ≤ (((n - m : ℕ) : ℝ≥0∞) + m) * c := by gcongr
      _ = ((n - m : ℕ) : ℝ≥0∞) * c + m * c := add_mul _ _ _
      _ ≤ _ := by rw [← h2]; gcongr
  calc _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + (∑ t ∈ Finset.range n, (if m ≤ t then c else 0) + (m : ℝ≥0∞) * c) := by
        gcongr
    _ = (∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => onHandTarget m rule (fun i => S.D i ω) k) t) ∂S.P
        + ∑ t ∈ Finset.range n, (if m ≤ t then c else 0)) + (m : ℝ≥0∞) * c := by
        rw [add_assoc]
    _ ≤ _ := by gcongr

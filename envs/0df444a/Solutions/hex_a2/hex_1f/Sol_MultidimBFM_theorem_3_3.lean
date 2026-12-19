-- Prove2me | solution 1 for MultidimBFM.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:21.855209+00:00
-- url     : https://prove2.me/submissions/e0ed6e48-7da5-4f45-b7cd-ed0d982e881d

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM

open Finset

private abbrev own1 (n : ℕ) : Fin n → Fin 1 := fun _ => 0
private def limited (n : ℕ) (i : Fin 1) :=
  {c ∈ additiveCostClass (own1 n) i | ∀ e, c {e} ≤ (n : ℝ)}
private noncomputable def cardV (n : ℕ) : Finset (Fin n) → ℝ := fun S => S.card
private noncomputable def flat (n : ℕ) (t : ℝ) : Profile n 1 := fun _ S => S.card * t
private noncomputable def price (n j : ℕ) : ℝ := n / ((j : ℝ) + 1)

private theorem group1 {n : ℕ} (i : Fin 1) : G (own1 n) i = univ := by
  ext j
  simp [G, Subsingleton.elim (own1 n j) i]

private theorem flatValid (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ n) :
    InClass (limited n) (flat n t) := by
  intro i
  exact ⟨⟨fun _ => t, fun _ => ht, fun S => by simp [flat, group1]⟩, fun e => by simpa [flat]⟩

private theorem priceValid (n j : ℕ) : InClass (limited n) (flat n (price n j)) := by
  apply flatValid
  · unfold price; positivity
  · rw [price, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (n : ℝ) * j by positivity]

private theorem flatOpt (n j : ℕ) (hj : j < n) :
    (j : ℝ) + 1 ≤ optAlg (own1 n) (cardV n) n (flat n (price n j)) := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := j + 1) (by simpa using Nat.succ_le_of_lt hj)
  let F := univ.filter (fun S => totalCost (own1 n) (flat n (price n j)) S ≤ n)
  have hm : S ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp [totalCost, group1, flat, hs, price]
    field_simp
    exact le_rfl
  rw [optAlg, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  exact (show (j : ℝ) + 1 = cardV n S by simp [cardV, hs]).trans_le (le_sup' (cardV n) hm)

private theorem update1 {n : ℕ} (c d : Profile n 1) : Function.update c 0 (d 0) = d := by
  funext i
  rw [Subsingleton.elim i 0, Function.update_self]

private theorem logBound (n : ℕ) (hn : 0 < n) :
    1 + Real.log n ≤ 4 * ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
  have aux (j : ℕ) : Real.log (↑(j + 1) + 1) - Real.log (↑j + 1) ≤ 2 * (1 / (↑j + 2)) := by
    push_cast
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx := sum_le_sum (s := range n) (fun j _ => aux j)
  rw [sum_range_sub (fun j : ℕ => Real.log (↑j + 1)), ← mul_sum] at hx
  simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at hx
  have hy := Real.log_le_log (Nat.cast_pos.mpr hn) (show (n : ℝ) ≤ n + 1 by linarith)
  have hz := single_le_sum (f := fun j : ℕ => 1 / ((j : ℝ) + 2))
    (fun j _ => by positivity) (mem_range.mpr hn)
  simp only [Nat.cast_zero, zero_add] at hz
  linarith

theorem solution :
    (∀ n : ℕ, 0 < n → ∀ M : DetMech n 1,
      M.IsBF (fun _ => 0) (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
          ∀ e, c {e} ≤ n}) n →
        ∃ c, InClass (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
            ∀ e, c {e} ≤ n}) c ∧
          ((M.alloc c).card : ℝ) ≤
            optAlg (fun _ => 0) (fun S => (S.card : ℝ)) n c / n) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ n : ℕ, 0 < n → ∀ M : LotteryMech n 1,
      M.IsBFInExpectation (fun _ => 0) (fun i => {c ∈ additiveCostClass
          (fun _ : Fin n => (0 : Fin 1)) i | ∀ e, c {e} ≤ n}) n →
        ∃ c, InClass (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
            ∀ e, c {e} ≤ n}) c ∧
          M.expValue (fun S => (S.card : ℝ)) c ≤
            Cst * optAlg (fun _ => 0) (fun S => (S.card : ℝ)) n c / (1 + Real.log n)) := by
  classical
  constructor
  · intro n hn M hM
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let c := flat n n
    let d := flat n 1
    have hc : InClass (limited n) c := flatValid n hn'.le le_rfl
    have hd : InClass (limited n) d := flatValid n zero_le_one hn1
    by_cases h : (M.alloc c).card = 0
    · refine ⟨c, hc, ?_⟩
      have hx : 1 ≤ optAlg (own1 n) (cardV n) n c := by simpa [c, price] using flatOpt n 0 hn
      rw [h, Nat.cast_zero]
      exact div_nonneg (by exact le_trans zero_le_one hx) hn'.le
    have hir := hM.2.1 c hc 0
    have htr := hM.1 d hd 0 _ (hc 0)
    rw [update1 d c] at htr
    have hb := hM.2.2.2 d hd
    change 0 ≤ M.utility (own1 n) 0 (c 0) c at hir
    change M.utility (own1 n) 0 (d 0) c ≤ M.utility (own1 n) 0 (d 0) d at htr
    simp only [DetMech.utility, group1, inter_univ] at hir htr
    simp only [show ∀ S, c 0 S = S.card * (n : ℝ) from fun _ => rfl] at hir
    simp only [show ∀ S, d 0 S = S.card * (1 : ℝ) from fun _ => rfl, mul_one] at htr
    simp at hb
    have hh : (1 : ℝ) ≤ (M.alloc c).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hcard : ((M.alloc d).card : ℝ) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hn1)]
    refine ⟨d, hd, hcard.trans ((le_div_iff₀ hn').mpr ?_)⟩
    have ho := flatOpt n (n - 1) (by omega)
    have he : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    have he' : price n (n - 1) = 1 := by rw [price, he, div_self hn'.ne']
    rw [he, he'] at ho
    rw [one_mul]
    exact ho
  · refine ⟨4, by norm_num, ?_⟩
    intro n hn M hM
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < 1 + Real.log n := by linarith [Real.log_nonneg hn1]
    let c := fun j => flat n (price n j)
    let q := fun j => M.expValue (cardV n) (c j)
    let u := fun j => M.expUtility (own1 n) 0 (c j 0) (c j)
    have util (i j) : M.expUtility (own1 n) 0 (c i 0) (c j) =
        M.expPayment (c j) - price n i * q j := by
      unfold q LotteryMech.expPayment LotteryMech.expUtility LotteryMech.expValue
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      simp only [group1, inter_univ, Fin.sum_univ_one, cardV]
      change M.prob (c j) S * (M.pay (c j) S 0 - S.card * price n i) = _
      ring
    have hu (j) : u j = M.expPayment (c j) - price n j * q j := util j j
    have h0 : 0 ≤ u 0 := by
      apply sum_nonneg
      intro S _
      have hp := (hM.1 (c 0) (priceValid n 0)).1 S
      rcases hp.eq_or_lt with he | hlt
      · rw [← he, zero_mul]
      · exact mul_nonneg hp (sub_nonneg.mpr (hM.2.2.2.1 (c 0) (priceValid n 0) S hlt 0))
    have hq : 0 ≤ q n := sum_nonneg fun S _ => mul_nonneg
      ((hM.1 (c n) (priceValid n n)).1 S) (by unfold cardV; positivity)
    have hu' : u n ≤ n := by
      rw [hu]
      exact (sub_le_self _ (mul_nonneg (by unfold price; positivity) hq)).trans
        (hM.2.2.1 (c n) (priceValid n n))
    have hstep (j : ℕ) : (price n j - price n (j + 1)) * q j ≤ u (j+1) - u j := by
      have h := hM.2.1 (c (j+1)) (priceValid n _) 0 _ (priceValid n j 0)
      rw [update1 (c (j+1)) (c j)] at h
      change M.expUtility (own1 n) 0 (c (j+1) 0) (c j) ≤ u (j+1) at h
      rw [util] at h
      linarith [hu j]
    by_contra! hnex
    have gain (j : ℕ) (hj : j ∈ range n) :
        4 * n / (1 + Real.log n) * (1 / ((j : ℝ) + 2)) < u (j+1) - u j := by
      have hval : 4 * optAlg (own1 n) (cardV n) n (c j) / (1 + Real.log n) < q j :=
        hnex (c j) (priceValid n j)
      have hlt : 4 * ((j : ℝ) + 1) / (1 + Real.log n) < q j := lt_of_le_of_lt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (flatOpt n j (mem_range.mp hj)) (by norm_num)) hlog.le) hval
      have hp : price n j - price n (j+1) = (n : ℝ) / (((j : ℝ) + 1) * (j + 2)) := by
        unfold price
        push_cast
        field_simp
        ring
      apply lt_of_lt_of_le _ (hstep j)
      rw [hp]
      refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hlt (by positivity :
        0 < (n : ℝ) / (((j : ℝ) + 1) * (j + 2))))
      field_simp
    have hb := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') gain
    rw [sum_range_sub u, ← mul_sum] at hb
    have hlow : (n : ℝ) ≤ 4 * n / (1 + Real.log n) * ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      nlinarith only [mul_le_mul_of_nonneg_left (logBound n hn) hn'.le]
    linarith

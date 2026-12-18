-- Prove2me | solution 1 for AutobidInapprox.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:16:32.879727+00:00
-- url     : https://prove2.me/submissions/9af27732-3247-4d1a-811f-bddcc0587744

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem lib_highestOther_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lib_bid_le_highestOther (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lib_highestOther_le (m : N → ℝ) (i : N) (j : S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lib_highestOther_eq (m : N → ℝ) (i i' : N) (h : i' ≠ i) (j : S)
    (hc : 0 ≤ I.bid m i' j) (hle : ∀ i'', i'' ≠ i → I.bid m i'' j ≤ I.bid m i' j) :
    I.highestOther m i j = I.bid m i' j :=
  le_antisymm (I.lib_highestOther_le m i j hc hle) (I.lib_bid_le_highestOther m h j)

theorem lib_price_ge_highestOther (m : N → ℝ) (i : N) (j : S) :
    I.highestOther m i j ≤ I.price m i j := le_max_right _ _

theorem lib_price_ge_reserve (m : N → ℝ) (i : N) (j : S) :
    I.effReserve i j ≤ I.price m i j := le_max_left _ _

theorem lib_price_eq_of_zero (m : N → ℝ) (i : N) (j : S) (h : I.effReserve i j = 0) :
    I.price m i j = I.highestOther m i j := by
  unfold price; rw [h]; exact max_eq_right (I.lib_highestOther_nonneg m i j)

section eq
variable {I} {m : N → ℝ} {x : N → S → ℝ}

theorem lib_m_ge (h : I.IsEquilibrium m x) (i : N) : 1 ≤ m i := (h.1 i).1
theorem lib_m_le (h : I.IsEquilibrium m x) (i : N) : m i ≤ I.M := (h.1 i).2
theorem lib_x_nonneg (h : I.IsEquilibrium m x) (i : N) (j : S) : 0 ≤ x i j := (h.2.1 i j).1
theorem lib_x_le_one (h : I.IsEquilibrium m x) (i : N) (j : S) : x i j ≤ 1 := (h.2.1 i j).2
theorem lib_top_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.IsTopBid m i j := (h.2.2.1 i j hx).1
theorem lib_res_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.effReserve i j ≤ I.bid m i j := (h.2.2.1 i j hx).2
theorem lib_x_zero_of_lt (h : I.IsEquilibrium m x) {i i' : N} {j : S}
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  rcases (lib_x_nonneg h i j).lt_or_eq with hx | hx
  · exact absurd ((lib_top_of_pos h hx) i') (not_le.2 hlt)
  · exact hx.symm
theorem lib_sum_le (h : I.IsEquilibrium m x) (j : S) : ∑ i, x i j ≤ 1 := (h.2.2.2.1 j).1
theorem lib_ros (h : I.IsEquilibrium m x) (i : N) :
    ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j := h.2.2.2.2.1 i
theorem lib_pacing (h : I.IsEquilibrium m x) (i : N) (hi : m i ≠ I.M) :
    ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j := h.2.2.2.2.2 i hi

/-- Some autobidder has a highest bid on every item (when there is an autobidder). -/
theorem lib_exists_top [Nonempty N] (m : N → ℝ) (j : S) : ∃ i, I.IsTopBid m i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

/-- An item whose top bidders face no reserve price is fully allocated. -/
theorem lib_sum_eq_one (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j = 0) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).1; rw [hr] at this; exact absurd this (lt_irrefl 0)
  · exact heq
end eq

end AutobidInapprox.Instance


open AutobidInapprox AutobidInapprox.Instance in
theorem solution (r v M : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hM : 2 < M) (m : Fin 3 → ℝ)
    (x : Fin 3 → Fin 3 → ℝ) (heq : (reserveGadget r v M).IsEquilibrium m x) :
    m 0 = 1 ∧ m 1 = 2 ∧ max (m 0 * r) (m 1 * (r / 2)) = r := by
  set I := reserveGadget r v M with hIdef
  have hv00 : I.val 0 0 = 0 := by simp [hIdef, reserveGadget]
  have hv01 : I.val 0 1 = 2 * r := by simp [hIdef, reserveGadget]
  have hv02 : I.val 0 2 = r := by simp [hIdef, reserveGadget]
  have hv10 : I.val 1 0 = r / 2 := by simp [hIdef, reserveGadget]
  have hv11 : I.val 1 1 = r := by simp [hIdef, reserveGadget]
  have hv12 : I.val 1 2 = r / 2 := by simp [hIdef, reserveGadget]
  have hv20 : I.val 2 0 = 0 := by simp [hIdef, reserveGadget]
  have hv21 : I.val 2 1 = 0 := by simp [hIdef, reserveGadget]
  have hIM : I.M = M := rfl
  have hres : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [hIdef, reserveGadget, Instance.effReserve]
  have hpr : ∀ i j, I.price m i j = I.highestOther m i j := fun i j =>
    I.lib_price_eq_of_zero m i j (hres i j)
  have hb : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have ha1 := lib_m_ge heq 0
  have hb1 := lib_m_ge heq 1
  have ht1 := lib_m_ge heq 2
  have hxn := lib_x_nonneg heq
  -- item 0 goes to autobidder 1 at price 0
  have hx00 : x 0 0 = 0 := lib_x_zero_of_lt heq (i' := 1) (by rw [hb, hb, hv00, hv10, mul_zero]; exact mul_pos (by linarith) (by linarith))
  have hx20 : x 2 0 = 0 := lib_x_zero_of_lt heq (i' := 1) (by rw [hb, hb, hv20, hv10, mul_zero]; exact mul_pos (by linarith) (by linarith))
  have htop10 : I.IsTopBid m 1 0 := by
    intro i'; fin_cases i'
    · show I.bid m 0 0 ≤ I.bid m 1 0
      rw [hb, hb, hv00, hv10, mul_zero]; exact (mul_pos (by linarith) (by linarith)).le
    · exact le_rfl
    · show I.bid m 2 0 ≤ I.bid m 1 0
      rw [hb, hb, hv20, hv10, mul_zero]; exact (mul_pos (by linarith) (by linarith)).le
  have hs0 := lib_sum_eq_one heq 0 1 htop10 (hres 1 0)
  rw [Fin.sum_univ_three, hx00, hx20] at hs0
  have hx10 : x 1 0 = 1 := by linarith
  have hp10 : I.price m 1 0 = 0 := by
    rw [hpr]; apply le_antisymm _ (I.lib_highestOther_nonneg m 1 0)
    apply I.lib_highestOther_le m 1 0 le_rfl
    intro i' hi'; fin_cases i'
    · simp [hb, hv00]
    · exact absurd rfl hi'
    · simp [hb, hv20]
  have hp01 : m 1 * r ≤ I.price m 0 1 := by
    rw [hpr, ← hv11]; exact I.lib_bid_le_highestOther m (by decide) 1
  have hp02 : m 1 * (r / 2) ≤ I.price m 0 2 := by
    rw [hpr, ← hv12]; exact I.lib_bid_le_highestOther m (by decide) 2
  have hp11 : m 0 * (2 * r) ≤ I.price m 1 1 := by
    rw [hpr, ← hv01]; exact I.lib_bid_le_highestOther m (by decide) 1
  have hp12 : m 0 * r ≤ I.price m 1 2 := by
    rw [hpr, ← hv02]; exact I.lib_bid_le_highestOther m (by decide) 2
  have hros1 := lib_ros heq 1
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hx10, hp10, hv10, hv11, hv12] at hros1
  have hros0 := lib_ros heq 0
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hx00, hv00, hv01, hv02] at hros0
  have hp0n : 0 ≤ I.price m 0 0 := le_trans (I.lib_highestOther_nonneg m 0 0) (le_max_right _ _)
  -- key: if m 1 < 2 * m 0 and m 1 ≠ M we get a contradiction
  have key : m 1 < 2 * m 0 → m 1 ≠ M → False := by
    intro hlt hne
    have hx11 : x 1 1 = 0 := lib_x_zero_of_lt heq (i' := 0) (by rw [hb, hb, hv11, hv01]; have := mul_lt_mul_of_pos_right hlt hr; linarith)
    have hx12 : x 1 2 = 0 := lib_x_zero_of_lt heq (i' := 0) (by rw [hb, hb, hv12, hv02]; have := mul_lt_mul_of_pos_right hlt (half_pos hr); linarith)
    have hpac := lib_pacing heq 1 (by rw [hIM]; exact hne)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hx10, hx11, hx12, hp10, hv10] at hpac
    linarith
  -- step 1 : m 1 ≥ 2
  have hb2 : 2 ≤ m 1 := by
    by_contra hcon
    push_neg at hcon
    exact key (by linarith) (by intro h; rw [h] at hcon; linarith)
  -- step 2 : m 0 = 1
  have ha : m 0 = 1 := by
    by_contra hcon
    have hagt : 1 < m 0 := lt_of_le_of_ne ha1 (Ne.symm hcon)
    have hbgt : 2 < m 1 := by
      by_cases hbM : m 1 = M
      · rw [hbM]; exact hM
      · by_contra h2; push_neg at h2
        exact key (by linarith) hbM
    -- autobidder 0 wins nothing on items 1, 2
    have e1 : 0 ≤ x 0 1 * (I.price m 0 1 - 2 * r) := mul_nonneg (hxn 0 1) (by have := mul_lt_mul_of_pos_right hbgt hr; linarith)
    have e2 : 0 ≤ x 0 2 * (I.price m 0 2 - r) := mul_nonneg (hxn 0 2) (by have := mul_lt_mul_of_pos_right hbgt (half_pos hr); linarith)
    have e3 : x 0 1 * (I.price m 0 1 - 2 * r) = 0 := by
      have := mul_nonneg (hxn 0 0) hp0n
      linarith [hros0, e1, e2, this]
    have h01 : x 0 1 = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact h
      · exfalso; have := mul_lt_mul_of_pos_right hbgt hr; linarith
    have hx21 : x 2 1 = 0 := lib_x_zero_of_lt heq (i' := 1) (by rw [hb, hb, hv21, hv11, mul_zero]; exact mul_pos (by linarith) hr)
    obtain ⟨i, hi⟩ := I.lib_exists_top m 1
    have hs1 := lib_sum_eq_one heq 1 i hi (hres i 1)
    rw [Fin.sum_univ_three, h01, hx21] at hs1
    have hx11 : x 1 1 = 1 := by linarith
    rw [hx11] at hros1
    have f1 : x 1 2 * (m 0 * r) ≤ x 1 2 * I.price m 1 2 := mul_le_mul_of_nonneg_left hp12 (hxn 1 2)
    have f2 : x 1 2 * r ≤ x 1 2 * (m 0 * r) :=
      mul_le_mul_of_nonneg_left (by nlinarith [ha1, hr]) (hxn 1 2)
    have f3 : 0 ≤ x 1 2 * r := mul_nonneg (hxn 1 2) hr.le
    have f4 : 2 * r < m 0 * (2 * r) := by have := mul_lt_mul_of_pos_right hagt (by linarith : (0:ℝ) < 2 * r); linarith
    linarith
  -- step 3 : m 1 = 2
  have hbb : m 1 = 2 := by
    by_contra hcon
    have hbgt : 2 < m 1 := lt_of_le_of_ne hb2 (Ne.symm hcon)
    have h01 : x 0 1 = 0 := lib_x_zero_of_lt heq (i' := 1) (by rw [hb, hb, hv01, hv11, ha]; have := mul_lt_mul_of_pos_right hbgt hr; linarith)
    have hx21 : x 2 1 = 0 := lib_x_zero_of_lt heq (i' := 1) (by rw [hb, hb, hv21, hv11, mul_zero]; exact mul_pos (by linarith) hr)
    obtain ⟨i, hi⟩ := I.lib_exists_top m 1
    have hs1 := lib_sum_eq_one heq 1 i hi (hres i 1)
    rw [Fin.sum_univ_three, h01, hx21] at hs1
    have hx11 : x 1 1 = 1 := by linarith
    rw [hx11] at hros1
    rw [ha] at hp11 hp12
    have f1 : x 1 2 * (1 * r) ≤ x 1 2 * I.price m 1 2 := mul_le_mul_of_nonneg_left hp12 (hxn 1 2)
    have f3 : 0 ≤ x 1 2 * r := mul_nonneg (hxn 1 2) hr.le
    linarith
  refine ⟨ha, hbb, ?_⟩
  rw [ha, hbb]; rw [max_eq_left (by linarith)]; ring

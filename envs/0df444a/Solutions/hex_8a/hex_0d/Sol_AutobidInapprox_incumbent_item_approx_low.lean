-- Prove2me | solution 1 for AutobidInapprox.incumbent_item_approx_low
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:11:11.348897+00:00
-- url     : https://prove2.me/submissions/ef4da1af-4bd4-450a-9958-0aba9609eb13

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_4c.hex_47.Thm_AutobidInapprox_edge_item_approx

open AutobidInapprox

theorem iil_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', by simpa using h, le_rfl⟩)

theorem iil_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j := by
  classical
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem iil_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ b) :
    I.highestOther m i j ≤ b := by
  classical
  unfold Instance.highestOther
  refine (Finset.fold_max_le _).2 ⟨hb, ?_⟩
  intro i' hi'
  exact h i' (by simpa using hi')

theorem solution {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M) (m : N → ℝ) (x : N → S → ℝ)
    (h : I.IsApproxEquilibrium β m x) (hlow : ∀ σ, m (c σ) ≤ 1 + ε) :
    min 1 ((1 - β) ^ 2 * (1 + ε) * (1 / (1 + β) - 1 / I.M)) ≤ x edgeB incItem := by
  classical
  have hedge := (edge_item_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h).1
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hMpos : 0 < I.M := by linarith
  have hβ1 : β < 1 := by nlinarith
  have hne := hG.items_ne
  have hEB := hG.edge_ne_inc
  set E := edgeB
  set B := incB
  set z := x E incItem with hz
  set w := x B incItem with hw
  have hbidB : I.bid m B incItem = m B := by simp [Instance.bid, hG.val_inc_inc]
  have hbidE : I.bid m E incItem = m E * ((1 + ε) / I.M) := by simp [Instance.bid, hG.val_edge_inc]
  -- nobody else gets the incumbent item
  have hothers : ∀ i, i ≠ E → i ≠ B → x i incItem = 0 := by
    intro i hiE hiB
    by_contra hne0
    have hpos : 0 < x i incItem := lt_of_le_of_ne (hx i incItem).1 (Ne.symm hne0)
    have h1 := htop i incItem hpos B
    have h2 : I.bid m i incItem = 0 := by simp [Instance.bid, hG.val_other_inc i hiE hiB]
    rw [h2, hbidB] at h1
    have : 0 < (1 - β) * m B := mul_pos (by linarith) (by linarith [(hm B).1])
    linarith
  have hzw : z + w = 1 := by
    have := hsum incItem
    rw [Finset.sum_eq_add E B hEB (fun i _ hi => hothers i hi.1 hi.2) (by simp) (by simp)] at this
    exact this
  have hz1 : z ≤ 1 := (hx E incItem).2
  rcases eq_or_lt_of_le hz1 with hz1' | hzlt
  · rw [hz1']; exact min_le_left _ _
  apply le_trans (min_le_right _ _)
  have hwpos : 0 < w := by linarith
  -- RoS of the incumbent edge autobidder
  have hBros : (1 - β) * (m E * ((1 + ε) / I.M)) ≤ 1 := by
    have hR := hros B
    have hV : ∑ j, x B j * I.val B j = w := by
      rw [Finset.sum_eq_single incItem (fun j _ hj => by rw [hG.val_inc_rest j hj, mul_zero])
        (by simp), hG.val_inc_inc, mul_one]
    have hP : w * I.highestOther m B incItem ≤ ∑ j, x B j * I.highestOther m B j := by
      apply Finset.single_le_sum (f := fun j => x B j * I.highestOther m B j)
        (fun j _ => mul_nonneg (hx B j).1 (iil_ho_nonneg I m B j)) (Finset.mem_univ incItem)
    have hh : m E * ((1 + ε) / I.M) ≤ I.highestOther m B incItem := by
      rw [← hbidE]; exact iil_bid_le_ho I m hEB incItem
    rw [hV] at hR
    have h1 : (1 - β) * (w * (m E * ((1 + ε) / I.M))) ≤ w := by
      have := mul_le_mul_of_nonneg_left hh hwpos.le
      have := mul_le_mul_of_nonneg_left (le_trans this hP) (show 0 ≤ 1 - β by linarith)
      linarith
    have : w * ((1 - β) * (m E * ((1 + ε) / I.M))) ≤ w * 1 := by linarith
    exact le_of_mul_le_mul_left this hwpos
  -- the edge autobidder is not at the cap
  have hmE : m E ≠ I.M := by
    intro hcap
    rw [hcap, mul_div_cancel₀ _ hMpos.ne'] at hBros
    nlinarith
  have hpE := hpace E hmE
  -- value of the edge autobidder
  have hVE : ∑ j, x E j * I.val E j = (1 + ε) + z * ((1 + ε) / I.M) := by
    rw [Finset.sum_eq_add edgeItem incItem hne (fun j _ hj => by
      rw [hG.val_edge_rest j hj.1 hj.2, mul_zero]) (by simp) (by simp)]
    rw [hG.val_edge_edge, hG.val_edge_inc, hedge, one_mul]
  -- payment of the edge autobidder
  have hhedge : I.highestOther m E edgeItem ≤ (1 + ε) / I.M := by
    apply iil_ho_le I m E edgeItem (by positivity)
    intro i' hi'
    by_cases hc : ∃ σ, i' = c σ
    · obtain ⟨σ, rfl⟩ := hc
      simp only [Instance.bid, hG.val_c_edge]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hlow σ) hMpos.le
    · push Not at hc
      simp only [Instance.bid, hG.val_other_edge i' hi' hc, mul_zero]; positivity
  have hhinc : I.highestOther m E incItem ≤ m B := by
    apply iil_ho_le I m E incItem (by linarith [(hm B).1])
    intro i' hi'
    by_cases hiB : i' = B
    · rw [hiB, hbidB]
    · simp only [Instance.bid, hG.val_other_inc i' hi' hiB, mul_zero]; linarith [(hm B).1]
  have hrest : ∀ j, j ≠ edgeItem → j ≠ incItem → x E j * I.highestOther m E j = 0 := by
    intro j hj1 hj2
    by_cases hxj : x E j = 0
    · rw [hxj, zero_mul]
    · have hpos : 0 < x E j := lt_of_le_of_ne (hx E j).1 (Ne.symm hxj)
      have hle : I.highestOther m E j ≤ 0 := by
        apply iil_ho_le I m E j le_rfl
        intro i' _
        have h1 := htop E j hpos i'
        have h0 : I.bid m E j = 0 := by simp [Instance.bid, hG.val_edge_rest j hj1 hj2]
        rw [h0] at h1
        by_contra hcon; push Not at hcon
        have : 0 < (1 - β) * I.bid m i' j := mul_pos (by linarith) hcon
        linarith
      have := iil_ho_nonneg I m E j
      have : I.highestOther m E j = 0 := le_antisymm hle this
      rw [this, mul_zero]
  have hPE : ∑ j, x E j * I.highestOther m E j =
      I.highestOther m E edgeItem + z * I.highestOther m E incItem := by
    rw [Finset.sum_eq_add edgeItem incItem hne (fun j _ hj => hrest j hj.1 hj.2) (by simp) (by simp)]
    rw [hedge, one_mul]
  rw [hVE, hPE] at hpE
  have hz0 : 0 ≤ z := (hx E incItem).1
  -- z > 0
  have hzpos : 0 < z := by
    rcases eq_or_lt_of_le hz0 with h0 | h0
    · exfalso
      rw [← h0] at hpE
      simp only [zero_mul, add_zero] at hpE
      have h1 : 1 + ε ≤ (1 + β) * ((1 + ε) / I.M) := by
        have : (1 + β) * I.highestOther m E edgeItem ≤ (1 + β) * ((1 + ε) / I.M) :=
          mul_le_mul_of_nonneg_left hhedge (by linarith)
        linarith
      rw [mul_div_assoc', le_div_iff₀ hMpos] at h1
      nlinarith
    · exact h0
  -- near-top for the edge autobidder on the incumbent item
  have hBbound : (1 - β) ^ 2 * m B ≤ 1 := by
    have h1 := htop E incItem hzpos B
    rw [hbidB, hbidE] at h1
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - β by linarith)
    nlinarith
  have hmain : 1 + ε ≤ (1 + β) * ((1 + ε) / I.M + z * m B) := by
    have h1 : I.highestOther m E edgeItem + z * I.highestOther m E incItem ≤
        (1 + ε) / I.M + z * m B := by
      have := mul_le_mul_of_nonneg_left hhinc hz0
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + β by linarith)
    have h3 : 0 ≤ z * ((1 + ε) / I.M) := mul_nonneg hz0 (by positivity)
    linarith
  -- conclude
  have h1β : 0 < 1 + β := by linarith
  have hq : (1 + ε) / (1 + β) - (1 + ε) / I.M ≤ z * m B := by
    rw [div_sub_div _ _ h1β.ne' hMpos.ne', div_le_iff₀ (mul_pos h1β hMpos)]
    have : (1 + ε) * I.M ≤ (1 + β) * ((1 + ε) + z * m B * I.M) := by
      have h1 := mul_le_mul_of_nonneg_right hmain hMpos.le
      have e2 : (1 + β) * ((1 + ε) / I.M + z * m B) * I.M = (1 + β) * ((1 + ε) + z * m B * I.M) := by
        field_simp
      linarith
    nlinarith
  have e : (1 - β) ^ 2 * (1 + ε) * (1 / (1 + β) - 1 / I.M) =
      (1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + ε) / I.M) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hq (sq_nonneg (1 - β))
  have h2 : (1 - β) ^ 2 * (z * m B) ≤ z := by
    have := mul_le_mul_of_nonneg_left hBbound hz0
    nlinarith
  linarith

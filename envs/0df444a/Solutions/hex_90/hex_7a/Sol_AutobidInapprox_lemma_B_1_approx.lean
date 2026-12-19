-- Prove2me | solution 1 for AutobidInapprox.lemma_B_1_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:35.031977+00:00
-- url     : https://prove2.me/submissions/2c8360ce-1829-4160-b2d8-381ae5326ec0

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem rba_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem rba_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem rba_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

/-- The real-arithmetic core: from the per-bidder facts to the bounds. -/
theorem rba_core (r β a b x01 x02 x11 x12 h01 h02 h11 h12 : ℝ) (hr : 0 < r) (hβ0 : 0 ≤ β)
    (hβ : β < 1 / 6) (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hx01 : 0 ≤ x01) (hx02 : 0 ≤ x02) (hx11 : 0 ≤ x11) (hx12 : 0 ≤ x12) (hx12u : x12 ≤ 1)
    (hs1 : x01 + x11 = 1)
    (g01 : b * r ≤ h01) (g02 : b * (r / 2) ≤ h02) (g11 : a * (2 * r) ≤ h11) (g12 : a * r ≤ h12)
    -- RoS of Autobidder 1 (items 2 and target; item 1 contributes 0 value and ≥ 0 payment)
    (ros1 : (1 - β) * (x01 * h01 + x02 * h02) ≤ x01 * (2 * r) + x02 * r)
    -- RoS of Autobidder 2 (item 1 is free)
    (ros2 : (1 - β) * (x11 * h11 + x12 * h12) ≤ r / 2 + x11 * r + x12 * (r / 2))
    -- near-top on item 2 for Autobidder 2 against Autobidder 1, if it wins some
    (top11 : 0 < x11 → (1 - β) * (a * (2 * r)) ≤ b * r)
    -- near-top on the target item for Autobidder 2 against Autobidder 1, if it wins some
    (top12 : 0 < x12 → (1 - β) * (a * r) ≤ b * (r / 2))
    -- maximal pacing of Autobidder 2 when it wins nothing of item 2
    (pace2 : x11 = 0 → r / 2 ≤ (1 + β) * (x12 * h12)) :
    (1 - β) ^ 2 * a ≤ 1 ∧ (1 - β) * b ≤ 2 := by
  have h1β : 0 < 1 - β := by linarith
  -- Autobidder 1 wins part of item 2
  have hx01pos : 0 < x01 := by
    by_contra hc
    have h0 : x01 = 0 := le_antisymm (not_lt.1 hc) hx01
    have h11' : x11 = 1 := by linarith
    rw [h11'] at ros2
    have k1 : (1 - β) * (x12 * (a * r)) ≤ (1 - β) * (x12 * h12) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g12 hx12) h1β.le
    have k2 : x12 * r ≤ x12 * (a * r) := by
      have : r ≤ a * r := by nlinarith
      exact mul_le_mul_of_nonneg_left this hx12
    have k3 : (1 - β) * (1 * (a * (2 * r))) ≤ (1 - β) * (1 * h11) :=
      mul_le_mul_of_nonneg_left (by linarith) h1β.le
    have k4 : 2 * r ≤ a * (2 * r) := by nlinarith
    have k5 : β * (x12 * r) ≤ β * r := mul_le_mul_of_nonneg_left (by nlinarith) hβ0
    have k6 : (1 - β) * (x12 * r) ≤ (1 - β) * (x12 * (a * r)) :=
      mul_le_mul_of_nonneg_left k2 h1β.le
    have k7 : (1 - β) * (2 * r) ≤ (1 - β) * (a * (2 * r)) := mul_le_mul_of_nonneg_left k4 h1β.le
    nlinarith
  -- (1 - β) b ≤ 2 from the RoS constraint of Autobidder 1
  have hb2 : (1 - β) * b ≤ 2 := by
    have k1 : x01 * (b * r) ≤ x01 * h01 := mul_le_mul_of_nonneg_left g01 hx01
    have k2 : x02 * (b * (r / 2)) ≤ x02 * h02 := mul_le_mul_of_nonneg_left g02 hx02
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) h1β.le
    set w := r * (2 * x01 + x02) with hw
    have hwpos : 0 < w := by rw [hw]; nlinarith
    have e : (1 - β) * (x01 * (b * r) + x02 * (b * (r / 2))) = (1 - β) * b * w / 2 := by
      rw [hw]; ring
    have e2 : x01 * (2 * r) + x02 * r = w := by rw [hw]; ring
    have : (1 - β) * b * w ≤ 2 * w := by linarith
    exact le_of_mul_le_mul_right this hwpos
  refine ⟨?_, hb2⟩
  have hsq : (1 - β) ^ 2 * a = (1 - β) * ((1 - β) * a) := by ring
  rcases lt_or_eq_of_le hx11 with hpos | hzero
  · have k := top11 hpos
    -- (1-β) a ≤ b/2
    have k' : (1 - β) * a * (2 * r) ≤ b * r := by linarith
    have hab : (1 - β) * a ≤ b / 2 := by
      have : (1 - β) * a * (2 * r) ≤ b / 2 * (2 * r) := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have := mul_le_mul_of_nonneg_left hab h1β.le
    rw [hsq]; linarith
  · have hp := pace2 hzero.symm
    have hx12pos : 0 < x12 := by
      by_contra hc
      have h0 : x12 = 0 := le_antisymm (not_lt.1 hc) hx12
      rw [h0, zero_mul, mul_zero] at hp
      linarith
    have k := top12 hx12pos
    have hab : (1 - β) * a ≤ b / 2 := by
      have : (1 - β) * a * r ≤ b / 2 * r := by linarith
      exact le_of_mul_le_mul_right this hr
    have := mul_le_mul_of_nonneg_left hab h1β.le
    rw [hsq]; linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution (r v M β : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6)
    (hM : 2 < (1 - β) * M) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (h : (reserveGadget r v M).IsApproxEquilibrium β m x) :
    (1 - β) ^ 2 * m 0 ≤ 1 ∧ (1 - β) * m 1 ≤ 2 ∧ r ≤ max (m 0 * r) (m 1 * (r / 2)) ∧
      (1 - β) ^ 2 * max (m 0 * r) (m 1 * (r / 2)) ≤ r := by
  set G := reserveGadget r v M with hG
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hGM : G.M = M := rfl
  have bid : ∀ i j, G.bid m i j = m i * G.val i j := fun _ _ => rfl
  have v00 : G.val 0 0 = 0 := by simp [hG, reserveGadget]
  have v01 : G.val 0 1 = 2 * r := by simp [hG, reserveGadget]
  have v02 : G.val 0 2 = r := by simp [hG, reserveGadget]
  have v10 : G.val 1 0 = r / 2 := by simp [hG, reserveGadget]
  have v11 : G.val 1 1 = r := by simp [hG, reserveGadget]
  have v12 : G.val 1 2 = r / 2 := by simp [hG, reserveGadget]
  have v20 : G.val 2 0 = 0 := by simp [hG, reserveGadget]
  have v21 : G.val 2 1 = 0 := by simp [hG, reserveGadget]
  have ha := (hm 0).1
  have hb := (hm 1).1
  have h1β : 0 < 1 - β := by linarith
  -- item 1 (index 0) goes to Autobidder 2
  have hzero_of : ∀ i, G.val i 0 = 0 → x i 0 = 0 := by
    intro i hvi
    by_contra hne
    have hp := lt_of_le_of_ne (hx i 0).1 (Ne.symm hne)
    have k := htop i 0 hp 1
    rw [bid, bid, v10, hvi, mul_zero] at k
    have : 0 < (1 - β) * (m 1 * (r / 2)) := by
      apply mul_pos h1β; apply mul_pos (by linarith); linarith
    linarith
  have hx00 := hzero_of 0 v00
  have hx20 := hzero_of 2 v20
  have hx10 : x 1 0 = 1 := by
    have := hsum 0; rw [Fin.sum_univ_three, hx00, hx20] at this; linarith
  -- the target autobidder gets none of item 2 (index 1)
  have hx21 : x 2 1 = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (hx 2 1).1 (Ne.symm hne)
    have k := htop 2 1 hp 0
    rw [bid, bid, v01, v21, mul_zero] at k
    have : 0 < (1 - β) * (m 0 * (2 * r)) := by
      apply mul_pos h1β; apply mul_pos (by linarith); linarith
    linarith
  have hs1 : x 0 1 + x 1 1 = 1 := by
    have := hsum 1; rw [Fin.sum_univ_three, hx21] at this; linarith
  -- price bounds
  have g01 : m 1 * r ≤ G.highestOther m 0 1 := by
    have := rba_bid_le_ho G m (by decide : (1 : Fin 3) ≠ 0) 1; rwa [bid, v11] at this
  have g02 : m 1 * (r / 2) ≤ G.highestOther m 0 2 := by
    have := rba_bid_le_ho G m (by decide : (1 : Fin 3) ≠ 0) 2; rwa [bid, v12] at this
  have g11 : m 0 * (2 * r) ≤ G.highestOther m 1 1 := by
    have := rba_bid_le_ho G m (by decide : (0 : Fin 3) ≠ 1) 1; rwa [bid, v01] at this
  have g12 : m 0 * r ≤ G.highestOther m 1 2 := by
    have := rba_bid_le_ho G m (by decide : (0 : Fin 3) ≠ 1) 2; rwa [bid, v02] at this
  have h10 : G.highestOther m 1 0 ≤ 0 := by
    apply rba_ho_le G m 1 0 le_rfl
    intro i' hi'
    fin_cases i'
    · simp [bid, v00]
    · exact absurd rfl hi'
    · simp [bid, v20]
  -- RoS constraints
  have ros1 : (1 - β) * (x 0 1 * G.highestOther m 0 1 + x 0 2 * G.highestOther m 0 2) ≤
      x 0 1 * (2 * r) + x 0 2 * r := by
    have k := hros 0
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hx00, v01, v02] at k
    simp only [zero_mul, zero_add] at k
    exact k
  have ros2 : (1 - β) * (x 1 1 * G.highestOther m 1 1 + x 1 2 * G.highestOther m 1 2) ≤
      r / 2 + x 1 1 * r + x 1 2 * (r / 2) := by
    have k := hros 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hx10, v10, v11, v12] at k
    have hn := rba_ho_nonneg G m 1 0
    have : (1 - β) * (1 * G.highestOther m 1 0) ≥ 0 := mul_nonneg h1β.le (by linarith)
    nlinarith
  have top11 : 0 < x 1 1 → (1 - β) * (m 0 * (2 * r)) ≤ m 1 * r := by
    intro hp; have k := htop 1 1 hp 0; rwa [bid, bid, v01, v11] at k
  have top12 : 0 < x 1 2 → (1 - β) * (m 0 * r) ≤ m 1 * (r / 2) := by
    intro hp; have k := htop 1 2 hp 0; rwa [bid, bid, v02, v12] at k
  -- (1-β) m₂ ≤ 2 first, needed for pacing; obtain it via the core with a dummy pacing? Do it directly.
  have hcore := fun (pace2 : x 1 1 = 0 → r / 2 ≤ (1 + β) * (x 1 2 * G.highestOther m 1 2)) =>
    rba_core r β (m 0) (m 1) (x 0 1) (x 0 2) (x 1 1) (x 1 2) _ _ _ _ hr hβ0 hβ ha hb
      (hx 0 1).1 (hx 0 2).1 (hx 1 1).1 (hx 1 2).1 (hx 1 2).2 hs1 g01 g02 g11 g12 ros1 ros2
      top11 top12 pace2
  -- the bound (1-β) m₂ ≤ 2 does not need pacing: derive it from the core with any pacing
  -- hypothesis is circular, so prove m₂ ≠ M separately from Autobidder 1's RoS.
  have hb2 : (1 - β) * m 1 ≤ 2 := by
    -- Autobidder 1 wins part of item 2 or of the target item; reuse core's first steps
    by_cases hz : x 1 1 = 0
    · -- then x 0 1 = 1 and RoS of Autobidder 1 gives it
      have hx01 : x 0 1 = 1 := by linarith
      rw [hx01] at ros1
      have k1 : 1 * (m 1 * r) ≤ 1 * G.highestOther m 0 1 := by linarith
      have k2 : x 0 2 * (m 1 * (r / 2)) ≤ x 0 2 * G.highestOther m 0 2 :=
        mul_le_mul_of_nonneg_left g02 (hx 0 2).1
      have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) h1β.le
      set w := r * (2 + x 0 2) with hw
      have hwpos : 0 < w := by rw [hw]; nlinarith [(hx 0 2).1]
      have e : (1 - β) * (1 * (m 1 * r) + x 0 2 * (m 1 * (r / 2))) = (1 - β) * m 1 * w / 2 := by
        rw [hw]; ring
      have e2 : 1 * (2 * r) + x 0 2 * r = w := by rw [hw]; ring
      have : (1 - β) * m 1 * w ≤ 2 * w := by linarith
      exact le_of_mul_le_mul_right this hwpos
    · exact (hcore (fun h => absurd h hz)).2
  have hm1M : m 1 ≠ G.M := by
    rw [hGM]; intro he; rw [he] at hb2; linarith
  have pace2 : x 1 1 = 0 → r / 2 ≤ (1 + β) * (x 1 2 * G.highestOther m 1 2) := by
    intro hz
    have k := hpace 1 hm1M
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hx10, hz, v10, v11, v12] at k
    have hn := rba_ho_nonneg G m 1 0
    have hx12 := (hx 1 2).1
    have : 0 ≤ x 1 2 * (r / 2) := mul_nonneg hx12 (by linarith)
    have e : (1 + β) * (1 * G.highestOther m 1 0 + 0 * G.highestOther m 1 1 +
        x 1 2 * G.highestOther m 1 2) = (1 + β) * G.highestOther m 1 0 +
        (1 + β) * (x 1 2 * G.highestOther m 1 2) := by ring
    have : (1 + β) * G.highestOther m 1 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h10
    linarith
  obtain ⟨hA, hB⟩ := hcore pace2
  refine ⟨hA, hB, le_max_of_le_left (by nlinarith), ?_⟩
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · have := mul_le_mul_of_nonneg_right hA hr.le; linarith
  · have hq : (1 - β) ^ 2 * (m 1 * (r / 2)) = (1 - β) * ((1 - β) * m 1) * (r / 2) := by ring
    rw [hq]
    have k1 : (1 - β) * ((1 - β) * m 1) ≤ (1 - β) * 2 := mul_le_mul_of_nonneg_left hB h1β.le
    have k2 := mul_le_mul_of_nonneg_right k1 (by linarith : (0:ℝ) ≤ r / 2)
    have k3 : 0 ≤ β * r := mul_nonneg hβ0 hr.le
    have e : (1 - β) * 2 * (r / 2) = r - β * r := by ring
    linarith

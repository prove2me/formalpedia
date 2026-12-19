-- Prove2me | solution 1 for AutobidInapprox.and_gadget_robust_ext_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:17:18.285944+00:00
-- url     : https://prove2.me/submissions/7973d94a-f3a9-4c13-9602-05c18b60fca6

import Mathlib
import Theorems.hex_9c.hex_f7.Thm_AutobidInapprox_reserve_sim_price_approx
import Theorems.hex_89.hex_e1.Thm_AutobidInapprox_nand_gadget_high_robust_approx
import Theorems.hex_e1.hex_94.Thm_AutobidInapprox_nand_gadget_low_ext_approx
import Theorems.hex_ab.hex_4e.Thm_AutobidInapprox_not_gadget_high_robust_ext_approx
import Theorems.hex_39.hex_17.Thm_AutobidInapprox_not_gadget_low_ext_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε δ β : ℝ)
    (a b c o A₃ B₃ A₄ B₄ A₆ B₆ A₇ B₇ : N)
    (k₁ k₂ k₃ k₄ i₁ i₂ i₃ j₃₁ j₃₂ j₄₁ j₄₂ j₆₁ j₆₂ j₇₁ j₇₂ : S)
    (hca : c ≠ a) (hcb : c ≠ b) (hoc : o ≠ c)
    (hk12 : k₁ ≠ k₂) (hk13 : k₁ ≠ k₃) (hk14 : k₁ ≠ k₄) (hk23 : k₂ ≠ k₃) (hk24 : k₂ ≠ k₄)
    (hk34 : k₃ ≠ k₄) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    -- the NAND gadget (inputs a, b; output c)
    (va : I.val a k₁ = 1 / (2 * I.M)) (ua₁ : ∀ i, i ≠ a → i ≠ c → I.val i k₁ = 0)
    (vb : I.val b k₂ = 1 / (2 * I.M)) (ub₂ : ∀ i, i ≠ b → i ≠ c → I.val i k₂ = 0)
    (vc1 : I.val c k₁ = 1 / 2 + ε) (vc2 : I.val c k₂ = 1 / 2 + ε) (vc3 : I.val c k₃ = 1)
    (vc4 : I.val c k₄ = 1 / (2 * I.M))
    -- the NOT gadget (input c; output o)
    (vci : I.val c i₁ = 1 / I.M) (ui₁ : ∀ i, i ≠ c → i ≠ o → I.val i i₁ = 0)
    (vc0 : ∀ j, j ≠ k₁ → j ≠ k₂ → j ≠ k₃ → j ≠ k₄ → j ≠ i₁ → I.val c j = 0)
    (vo1 : I.val o i₁ = 1 + δ) (vo2 : I.val o i₂ = 1) (vo3 : I.val o i₃ = 1 / I.M)
    -- reserve gadget on k₃ (reserve value 1 + 3ε) for the NAND gadget
    (hA₃B₃ : A₃ ≠ B₃) (hcA₃ : c ≠ A₃) (hcB₃ : c ≠ B₃)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ k₃) (g3c : j₃₂ ≠ k₃)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2 * (1 + 3 * ε)) (vA₃t : I.val A₃ k₃ = 1 + 3 * ε)
    (vB₃1 : I.val B₃ j₃₁ = (1 + 3 * ε) / 2) (vB₃2 : I.val B₃ j₃₂ = 1 + 3 * ε) (vB₃t : I.val B₃ k₃ = (1 + 3 * ε) / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ k₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ k₃ → I.val B₃ j = 0)
    (w31 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w32 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (u3 : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ c → I.val i k₃ = 0)
    -- reserve gadget on k₄ (reserve value 1/2) for the NAND gadget
    (hA₄B₄ : A₄ ≠ B₄) (hcA₄ : c ≠ A₄) (hcB₄ : c ≠ B₄)
    (g4a : j₄₁ ≠ j₄₂) (g4b : j₄₁ ≠ k₄) (g4c : j₄₂ ≠ k₄)
    (vA₄1 : I.val A₄ j₄₁ = 0) (vA₄2 : I.val A₄ j₄₂ = 1) (vA₄t : I.val A₄ k₄ = 1 / 2)
    (vB₄1 : I.val B₄ j₄₁ = 1 / 4) (vB₄2 : I.val B₄ j₄₂ = 1 / 2) (vB₄t : I.val B₄ k₄ = 1 / 4)
    (vA₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ k₄ → I.val A₄ j = 0)
    (vB₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ k₄ → I.val B₄ j = 0)
    (w41 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₁ = 0) (w42 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₂ = 0)
    (u4 : ∀ i, i ≠ A₄ → i ≠ B₄ → i ≠ c → I.val i k₄ = 0)
    -- reserve gadget on i₂ (reserve value 1 + 2δ) for the NOT gadget
    (hA₆B₆ : A₆ ≠ B₆) (hoA₆ : o ≠ A₆) (hoB₆ : o ≠ B₆)
    (g6a : j₆₁ ≠ j₆₂) (g6b : j₆₁ ≠ i₂) (g6c : j₆₂ ≠ i₂)
    (vA₆1 : I.val A₆ j₆₁ = 0) (vA₆2 : I.val A₆ j₆₂ = 2 * (1 + 2 * δ)) (vA₆t : I.val A₆ i₂ = 1 + 2 * δ)
    (vB₆1 : I.val B₆ j₆₁ = (1 + 2 * δ) / 2) (vB₆2 : I.val B₆ j₆₂ = 1 + 2 * δ) (vB₆t : I.val B₆ i₂ = (1 + 2 * δ) / 2)
    (vA₆0 : ∀ j, j ≠ j₆₁ → j ≠ j₆₂ → j ≠ i₂ → I.val A₆ j = 0)
    (vB₆0 : ∀ j, j ≠ j₆₁ → j ≠ j₆₂ → j ≠ i₂ → I.val B₆ j = 0)
    (w61 : ∀ i, i ≠ A₆ → i ≠ B₆ → I.val i j₆₁ = 0) (w62 : ∀ i, i ≠ A₆ → i ≠ B₆ → I.val i j₆₂ = 0)
    (u6 : ∀ i, i ≠ A₆ → i ≠ B₆ → i ≠ o → I.val i i₂ = 0)
    -- reserve gadget on i₃ (reserve value 1) for the NOT gadget
    (hA₇B₇ : A₇ ≠ B₇) (hoA₇ : o ≠ A₇) (hoB₇ : o ≠ B₇)
    (g7a : j₇₁ ≠ j₇₂) (g7b : j₇₁ ≠ i₃) (g7c : j₇₂ ≠ i₃)
    (vA₇1 : I.val A₇ j₇₁ = 0) (vA₇2 : I.val A₇ j₇₂ = 2) (vA₇t : I.val A₇ i₃ = 1)
    (vB₇1 : I.val B₇ j₇₁ = 1 / 2) (vB₇2 : I.val B₇ j₇₂ = 1) (vB₇t : I.val B₇ i₃ = 1 / 2)
    (vA₇0 : ∀ j, j ≠ j₇₁ → j ≠ j₇₂ → j ≠ i₃ → I.val A₇ j = 0)
    (vB₇0 : ∀ j, j ≠ j₇₁ → j ≠ j₇₂ → j ≠ i₃ → I.val B₇ j = 0)
    (w71 : ∀ i, i ≠ A₇ → i ≠ B₇ → I.val i j₇₁ = 0) (w72 : ∀ i, i ≠ A₇ → i ≠ B₇ → I.val i j₇₂ = 0)
    (u7 : ∀ i, i ≠ A₇ → i ≠ B₇ → i ≠ o → I.val i i₃ = 0)
    -- parameters
    (hε : 0 < ε) (hδ : 0 < δ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM2 : 2 < (1 - β) * I.M)
    (hβε : β * (3 + 3 * ε) < ε) (hβδ : β * (3 + 2 * δ) < δ)
    (hMε : 1 + 3 * ε < (1 - β) ^ 4 * I.M) (hMδ : 1 + 2 * δ < (1 - β) ^ 4 * I.M)
    (hεδ : 1 + 3 * ε ≤ (1 - β) ^ 3 * (1 + δ))
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (hA' : (1 + β) * ((1 + δ) / I.M) < 1 + δ)
    (hB' : (1 + β) * ((1 + δ) / I.M + (1 + 2 * δ) / (1 - β) ^ 2) < 2 + δ)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0) :
    ((1 - β) * I.M ≤ m a → (1 - β) * I.M ≤ m b → (1 - β) * I.M ≤ m o) ∧
      (m a ≤ 1 + ε → (1 - β) ^ 3 * m o ≤ 1 + 2 * δ) ∧
      (m b ≤ 1 + ε → (1 - β) ^ 3 * m o ≤ 1 + 2 * δ) := by
  have h1β : 0 < 1 - β := by linarith only [hβ]
  have hMpos : 0 < I.M := by
    by_contra hc; push Not at hc
    have : (1 - β) * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1β.le hc
    linarith only [this, hM2]
  have hMβ : 1 < (1 - β) * I.M := by linarith only [hM2]
  have hq4 : (1 - β) ^ 4 ≤ 1 := pow_le_one₀ h1β.le (by linarith only [hβ0])
  have hM1 : 1 + ε ≤ I.M := by
    have := mul_le_mul_of_nonneg_right hq4 hMpos.le
    linarith only [this, hMε, hε]
  have hβε' : β * (1 + 2 * ε) < 2 * ε := by nlinarith only [hβε, hβ0, hε, mul_nonneg hβ0 hε.le]
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  -- simulated reserve prices
  obtain ⟨hP3, hP3u⟩ := reserve_sim_price_approx I (1 + 3 * ε) β A₃ B₃ c j₃₁ j₃₂ k₃ hA₃B₃ hcA₃
    hcB₃ g3a g3b g3c vA₃1 vA₃2 vA₃t vB₃1 vB₃2 vB₃t vA₃0 vB₃0 w31 w32 u3 (by linarith only [hε]) hβ0 hβ hM2
    m x h
  obtain ⟨hP4, -⟩ := reserve_sim_price_approx I (1 / 2) β A₄ B₄ c j₄₁ j₄₂ k₄ hA₄B₄ hcA₄ hcB₄
    g4a g4b g4c vA₄1 (by rw [vA₄2]; norm_num) vA₄t (by rw [vB₄1]; norm_num) vB₄2
    (by rw [vB₄t]; norm_num) vA₄0 vB₄0 w41 w42 u4 (by norm_num) hβ0 hβ hM2 m x h
  obtain ⟨hQ2, hQ2u⟩ := reserve_sim_price_approx I (1 + 2 * δ) β A₆ B₆ o j₆₁ j₆₂ i₂ hA₆B₆ hoA₆
    hoB₆ g6a g6b g6c vA₆1 vA₆2 vA₆t vB₆1 vB₆2 vB₆t vA₆0 vB₆0 w61 w62 u6 (by linarith only [hδ]) hβ0 hβ hM2
    m x h
  obtain ⟨hQ3, -⟩ := reserve_sim_price_approx I 1 β A₇ B₇ o j₇₁ j₇₂ i₃ hA₇B₇ hoA₇ hoB₇
    g7a g7b g7c vA₇1 (by rw [vA₇2]; norm_num) vA₇t vB₇1 vB₇2 vB₇t vA₇0 vB₇0 w71 w72 u7 one_pos
    hβ0 hβ hM2 m x h
  -- prices set by a single competitor
  have key : ∀ (p q : N) (j : S) (w : ℝ), q ≠ p → 0 ≤ w → I.val p j = w →
      (∀ k, k ≠ p → k ≠ q → I.val k j = 0) → I.highestOther m q j = m p * w := by
    intro p q j w hqp hw vp vk
    have hmp := (h.1 p).1
    have hnn : 0 ≤ m p * w := mul_nonneg (by linarith only [hmp]) hw
    apply le_antisymm
    · unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hnn, ?_⟩
      intro k hk
      have hkq : k ≠ q := Finset.ne_of_mem_erase hk
      by_cases hkp : k = p
      · rw [hkp, bid, vp]
      · rw [bid, vk k hkp hkq, mul_zero]; exact hnn
    · have : I.bid m p j ≤ I.highestOther m q j :=
        (Finset.le_fold_max _).2
          (Or.inr ⟨p, Finset.mem_erase.2 ⟨Ne.symm hqp, Finset.mem_univ _⟩, le_rfl⟩)
      rwa [bid, vp] at this
  have hw2 : (0 : ℝ) ≤ 1 / (2 * I.M) := by positivity
  have hP1 := key a c k₁ _ hca hw2 va ua₁
  have hP2 := key b c k₂ _ hcb hw2 vb ub₂
  have hR1 := key c o i₁ _ hoc (by positivity) vci ui₁
  have half : ∀ p : N, m p * (1 / (2 * I.M)) ≤ 1 / 2 := by
    intro p
    rw [mul_one_div, div_le_iff₀ (by linarith only [hMpos])]
    have := (h.1 p).2; linarith only [this]
  have lowP : ∀ p : N, m p ≤ 1 + ε → m p * (1 / (2 * I.M)) ≤ (1 + ε) / (2 * I.M) := by
    intro p hp
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hp (by linarith only [hMpos])
  have fullP : ∀ p : N, (1 - β) * I.M ≤ m p → (1 - β) / 2 ≤ m p * (1 / (2 * I.M)) := by
    intro p hp
    rw [mul_one_div, le_div_iff₀ (by linarith only [hMpos])]
    linarith only [hp]
  -- the NAND output never wins the NOT gadget's input item
  have hδ1 : 1 < (1 - β) * (1 + δ) := by nlinarith only [hβδ, hβ0, hδ, mul_nonneg hβ0 hδ.le]
  have hxci : x c i₁ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (h.2.1 c i₁).1 (Ne.symm hne)
    have k := h.2.2.1 c i₁ hp o
    rw [bid, bid, vo1, vci] at k
    have hmo := (h.1 o).1
    have hmc : m c * (1 / I.M) ≤ 1 := by
      rw [mul_one_div, div_le_one hMpos]; exact (h.1 c).2
    have := mul_le_mul_of_nonneg_left hmo (by positivity : (0 : ℝ) ≤ (1 - β) * (1 + δ))
    linarith only [k, hmc, this, hδ1]
  have hv0c : ∀ j, j ≠ k₁ → j ≠ k₂ → j ≠ k₃ → j ≠ k₄ → x c j = 0 ∨ I.val c j = 0 := by
    intro j h1 h2 h3 h4
    by_cases hj : j = i₁
    · left; rw [hj]; exact hxci
    · right; exact vc0 j h1 h2 h3 h4 hj
  -- the NOT stage
  have notHigh : (1 - β) * I.M ≤ m c → (1 - β) ^ 3 * m o ≤ 1 + 2 * δ := by
    intro hc
    have lo : 1 - β ≤ I.highestOther m o i₁ := by
      rw [hR1, mul_one_div, le_div_iff₀ hMpos]; exact hc
    have up : I.highestOther m o i₁ ≤ 1 := by
      rw [hR1, mul_one_div, div_le_one hMpos]; exact (h.1 c).2
    exact not_gadget_high_robust_ext_approx I δ β o i₁ i₂ i₃ hi12 hi13 hi23 vo1 vo2 vo3 hδ hβ0
      hβδ hMδ m x h vo0 lo up hQ2 hQ2u hQ3
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    have hcl := nand_gadget_high_robust_approx I ε β c k₁ k₂ k₃ k₄ hk12 hk13 hk14 hk23 hk24 hk34
      vc1 vc2 vc3 vc4 hε hβ0 hβε hMε m x h hv0c (by rw [hP1]; exact fullP a ha)
      (by rw [hP1]; exact half a) (by rw [hP2]; exact fullP b hb) (by rw [hP2]; exact half b)
      hP3 hP3u hP4
    have hq3 : 0 < (1 - β) ^ 3 := by positivity
    have hmc : m c ≤ 1 + δ := le_of_mul_le_mul_left (by linarith only [hcl, hεδ]) hq3
    have p1 : I.highestOther m o i₁ ≤ (1 + δ) / I.M := by
      rw [hR1, mul_one_div]; exact div_le_div_of_nonneg_right hmc hMpos.le
    exact not_gadget_low_ext_approx I δ β o i₁ i₂ i₃ hi12 hi13 hi23 vo1 vo2 vo3 hδ hβ0
      (by linarith only [hβ]) hMβ hA' hB' m x h vo0 p1 hQ2u hQ3
  · intro ha
    exact notHigh (nand_gadget_low_ext_approx I ε β c k₁ k₂ k₃ k₄ hk12 hk13 hk14 hk23 hk24 hk34
      vc1 vc2 vc3 vc4 hε hβ0 hβε' hM1 hMβ hA hB m x h hv0c (by rw [hP1]; exact lowP a ha)
      (by rw [hP2]; exact half b) hP3u hP4)
  · intro hb
    exact notHigh (nand_gadget_low_ext_approx I ε β c k₂ k₁ k₃ k₄ (Ne.symm hk12) hk23 hk24 hk13
      hk14 hk34 vc2 vc1 vc3 vc4 hε hβ0 hβε' hM1 hMβ hA hB m x h
      (fun j a1 a2 a3 a4 => hv0c j a2 a1 a3 a4) (by rw [hP2]; exact lowP b hb)
      (by rw [hP1]; exact half a) hP3u hP4)

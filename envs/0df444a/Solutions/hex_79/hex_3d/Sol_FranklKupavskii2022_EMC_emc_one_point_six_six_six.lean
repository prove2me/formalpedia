-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emc_one_point_six_six_six
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:07.24802+00:00
-- url     : https://prove2.me/submissions/c64d4b91-ea98-40ab-b979-3a4e35058e5e

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Theorems.hex_93.hex_90.Thm_FranklKupavskii2022_EMC_emc_of_trace_empty_bound
import Theorems.hex_f0.hex_a1.Thm_FranklKupavskii2022_EMC_trace_empty_bound_of_emc
import Theorems.hex_06.hex_6f.Thm_FranklKupavskii2022_EMC_emcMax_lower_bound
import Theorems.hex_0f.hex_48.Thm_FranklKupavskii2022_EMC_emcMax_step
import Theorems.hex_4f.hex_b4.Thm_FranklKupavskii2022_EMC_emcMax_one_le
import Theorems.hex_6f.hex_e6.Thm_FranklKupavskii2022_EMC_emcMax_attained_initial

open FranklKupavskii2022.EMC

/-- Pascal-type identity for the EMC value. -/
theorem emc_pascal (n k s : ℕ) (hk : 1 ≤ k) (hn : s + 1 ≤ n) :
    (n - 1).choose k - (n - 1 - s).choose k + ((n - 1).choose (k - 1) - (n - 1 - s).choose (k - 1)) =
      n.choose k - (n - s).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have h1 : p + 1 - s = (p - s) + 1 := by omega
  simp only [Nat.add_sub_cancel, h1, Nat.choose_succ_succ']
  have a1 : (p - s).choose (j + 1) ≤ p.choose (j + 1) := Nat.choose_le_choose _ (by omega)
  have a2 : (p - s).choose j ≤ p.choose j := Nat.choose_le_choose _ (by omega)
  omega

set_option maxHeartbeats 2000000 in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      (s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1) ≤ n →
      emcMax n k s = n.choose k - (n - s).choose k := by
  set ε₁ : ℝ := min ε (1 / 2000) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁1 : ε₁ ≤ 1 / 2000 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  obtain ⟨sA, hA⟩ := emc_of_trace_empty_bound ε₁ hε₁0
  obtain ⟨sB, hB⟩ := trace_empty_bound_of_emc
  refine ⟨max (max sA sB) 10, fun s hs => ?_⟩
  have hsA : sA ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsB : sB ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs10 : 10 ≤ s := le_trans (le_max_right _ _) hs
  have hs10r : (10 : ℝ) ≤ s := by exact_mod_cast hs10
  set c : ℝ := 1666 / 1000 + ε₁ with hc
  have hc1 : (1666 / 1000 : ℝ) < c := by rw [hc]; linarith
  have hc2 : c ≤ 1666 / 1000 + 1 / 2000 := by rw [hc]; linarith
  -- main claim with ε₁
  have key : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, (s : ℝ) + c * s * ((k : ℝ) - 1) ≤ n →
      emcMax n k s = n.choose k - (n - s).choose k := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      intro n hn
      have hsn : s ≤ n := by
        have : (s : ℝ) ≤ n := by
          have : (0 : ℝ) ≤ c * s * (((j + 1 : ℕ) : ℝ) - 1) := by
            push_cast
            apply mul_nonneg (mul_nonneg (by linarith) (by positivity)); simp
          linarith
        exact_mod_cast this
      apply le_antisymm _ (emcMax_lower_bound n (j + 1) s hsn)
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        have := emcMax_one_le n s
        simp only [zero_add, Nat.choose_one_right]
        omega
      · have ih' := ih (by omega)
        -- k = j + 1 ≥ 2
        set k := j + 1 with hkdef
        have hk2 : 2 ≤ k := by omega
        have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have hkr : ((k : ℕ) : ℝ) - 1 = j := by rw [hkdef]; push_cast; ring
        set n₀ := ⌈(s : ℝ) + c * s * ((k : ℝ) - 1)⌉₊ with hn₀
        have hn₀le : n₀ ≤ n := Nat.ceil_le.mpr hn
        have hn₀ge : (s : ℝ) + c * s * ((k : ℝ) - 1) ≤ n₀ := Nat.le_ceil _
        have hn₀lt : (n₀ : ℝ) < (s : ℝ) + c * s * ((k : ℝ) - 1) + 1 := Nat.ceil_lt_add_one (by
          rw [hkr]; positivity)
        rw [hkr] at hn₀ge hn₀lt
        have hJ0 : (0:ℝ) ≤ j := by positivity
        have hcs0 : (1666/1000:ℝ) * s ≤ c * s := mul_le_mul_of_nonneg_right hc1.le (by positivity)
        have hcs1 : c * s ≤ (1666/1000 + 1/2000) * s := mul_le_mul_of_nonneg_right hc2 (by positivity)
        have e1 : 1666/1000*(s:ℝ)*j ≤ c*s*j := mul_le_mul_of_nonneg_right hcs0 hJ0
        have e2 : c*(s:ℝ)*j ≤ (1666/1000+1/2000)*s*j := mul_le_mul_of_nonneg_right hcs1 hJ0
        have e3 : c * (s:ℝ) ≤ c*s*j := le_mul_of_one_le_right (by nlinarith) hjr
        have e4 : 2 * (j:ℝ) ≤ (c*s - s) * j := mul_le_mul_of_nonneg_right (by nlinarith) hJ0
        have e5 : (5/3:ℝ)*s*j - (1666/1000+1/2000)*s*j ≥ 0 := by
          have : (0:ℝ) ≤ s*j := by positivity
          nlinarith
        have hs1n₀ : s + 1 ≤ n₀ := by
          have h : (s : ℝ) + 1 ≤ n₀ := by linarith
          exact_mod_cast h
        have hskn₀ : (s + 1) * k ≤ n₀ := by
          have h : (((s + 1) * k : ℕ) : ℝ) ≤ (n₀ : ℝ) := by
            push_cast; rw [hkdef]; push_cast; nlinarith
          exact_mod_cast h
        -- induction on n starting from n₀
        obtain ⟨d, rfl⟩ : ∃ d, n = n₀ + d := ⟨n - n₀, by omega⟩
        clear hn
        induction d with
        | zero =>
          simp only [add_zero]
          obtain ⟨F, hF, hinit, hν, hcard⟩ := emcMax_attained_initial n₀ k s
          rw [← hcard]
          apply hA s hsA k hk2 n₀ (by rw [hn₀]) F hF hinit hν
          -- the bound on |F(∅)|
          have hm1 : ((n₀ - s - 1 : ℕ) : ℝ) = (n₀ : ℝ) - s - 1 := by
            push_cast [Nat.sub_sub, hs1n₀]; ring
          have hlo : (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ ((n₀ - s - 1 : ℕ) : ℝ) := by
            rw [hm1, hkr]; linarith
          have hhi : ((n₀ - s - 1 : ℕ) : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) := by
            rw [hm1, hkr]; linarith
          have hemc : emcMax (n₀ - s - 1) (k - 1) s =
              (n₀ - s - 1).choose (k - 1) - (n₀ - s - 1 - s).choose (k - 1) := by
            have : k - 1 = j := by omega
            rw [this]
            apply ih'
            rw [hm1]; linarith
          have h1 := hB s hsB k hk2 n₀ hlo hhi hemc F hF hinit hν
          have h2 : (399 / 1000 : ℝ) * s * ((n₀ - s - 1).choose (k - 1) : ℝ) ≤
              s * (666 / 1666) * ((n₀ - s - 1).choose (k - 1) : ℝ) := by
            have : (0 : ℝ) ≤ s * ((n₀ - s - 1).choose (k - 1) : ℝ) := by positivity
            nlinarith
          linarith
        | succ d ihd =>
          have hstep := emcMax_step (n₀ + (d + 1)) k s (by omega) (by omega)
          have e1 : n₀ + (d + 1) - 1 = n₀ + d := by omega
          rw [e1, show k - 1 = j by omega, ih' (n₀ + d) (by push_cast; linarith)] at hstep
          have hd := ihd (by omega) (by omega)
          have hsn1 : s + 1 ≤ n₀ + (d + 1) := by omega
          have := emc_pascal (n₀ + (d + 1)) k s (by omega) hsn1
          rw [e1, show k - 1 = j by omega] at this
          omega
  intro k hk n hn
  apply key k hk n
  have h0 : (0 : ℝ) ≤ s * ((k : ℝ) - 1) := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact mul_nonneg (by positivity) (by linarith)
  have h1 : c * (s * ((k : ℝ) - 1)) ≤ (1666 / 1000 + ε) * (s * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) h0
  have e1 : c * s * ((k : ℝ) - 1) = c * (s * ((k : ℝ) - 1)) := by ring
  have e2 : (1666 / 1000 + ε) * s * ((k : ℝ) - 1) = (1666 / 1000 + ε) * (s * ((k : ℝ) - 1)) := by ring
  rw [e1]; rw [e2] at hn; linarith

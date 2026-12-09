-- Prove2me | solution 1 for Noba2021.Bridges.positiveShrinkingThresholdSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:57:21.02843+00:00
-- url     : https://prove2.me/submissions/33e5d89d-8464-4753-8165-1d48e7937b6c

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ l : ℕ → ℝ, Antitone l ∧ (∀ n, l n ∈ Ioo 0 a) ∧ Tendsto l atTop (𝓝 0) := by
  let l (n : ℕ) := a*(1/((n:ℝ)+1+1))
  have hd (n : ℕ) : 0 < (n:ℝ)+1+1 := by positivity
  refine ⟨l,?_,?_,?_⟩
  · intro m n hmn
    have H : (m:ℝ)+1+1 ≤ (n:ℝ)+1+1 := by gcongr
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hd m) H) ha.le
  · intro n
    refine ⟨mul_pos ha (one_div_pos.mpr (hd n)),?_⟩
    have h : (1:ℝ)/((n:ℝ)+1+1) < 1 := (div_lt_iff₀ (hd n)).mpr (by have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n; linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left h ha
  · have H : Tendsto (fun n : ℕ => 1/((n:ℝ)+1+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [l,mul_zero] using H.const_mul a

-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.poisson_h
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:13:20.572244+00:00
-- url     : https://prove2.me/submissions/12193295-ad92-480e-aa74-ad448a6fada2

import Mathlib
import Definitions.hex_fb.hex_92.Def_SampleCRS_AlmostGreedy_experiment
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma

set_option autoImplicit false
open scoped NNReal Nat
open SampleCRS.AlmostGreedy ProbabilityTheory

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    StaticProphetSec.poisE (h k) (k : ℝ≥0) =
      1 - (ProbabilityTheory.poissonMeasure (k : ℝ≥0)).real {k} ∧
    1 - (ProbabilityTheory.poissonMeasure (k : ℝ≥0)).real {k} =
      StaticProphetSec.gamma k := by
  set p : ℕ → ℝ := fun s => (poissonMeasure (k : ℝ≥0)).real {s} with hpdef
  have hp : ∀ s, p s = Real.exp (-(k : ℝ)) * (k : ℝ) ^ s / (s ! : ℝ) := by
    intro s; simp [hpdef, poissonMeasure_real_singleton]
  have hp0 : ∀ s, 0 ≤ p s := fun s => by rw [hp]; positivity
  have hsum : HasSum p 1 := by
    have := hasSum_one_poissonMeasure (k : ℝ≥0)
    convert this using 1; funext s; rw [hp]; simp
  have hS : Summable p := hsum.summable
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsucc : ∀ s, p (s + 1) = p s * (k / (s + 1)) := by
    intro s; rw [hp, hp, Nat.factorial_succ]; push_cast
    field_simp; ring
  refine ⟨?_, ?_⟩
  swap
  · unfold StaticProphetSec.gamma; rw [poissonMeasure_real_singleton]; simp
  -- acceptance-rate sum
  have hAR_lt : ∀ s, s < k → StaticProphetSec.AR k s = 1 := by
    intro s hs; unfold StaticProphetSec.AR
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    have : (s : ℝ) + 1 ≤ k := by exact_mod_cast hs
    linarith
  have hAR_ge : ∀ s, k ≤ s → StaticProphetSec.AR k s * p s = p (s + 1) := by
    intro s hs; unfold StaticProphetSec.AR
    rw [min_eq_right, hsucc]; · ring
    rw [div_le_one (by positivity)]
    have : (k : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hARle : ∀ s, StaticProphetSec.AR k s * p s ≤ p s := fun s =>
    mul_le_of_le_one_left (hp0 s) (min_le_left _ _)
  have hAR0 : ∀ s, 0 ≤ StaticProphetSec.AR k s := fun s =>
    le_min zero_le_one (by positivity)
  have hSAR : Summable (fun s => StaticProphetSec.AR k s * p s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (hAR0 s) (hp0 s)) hARle hS
  have hminle : ∀ s : ℕ, min (k : ℝ) s * p s ≤ k * p s := fun s =>
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hp0 s)
  have hSM : Summable (fun s : ℕ => min (k : ℝ) s * p s) :=
    Summable.of_nonneg_of_le (fun s : ℕ => mul_nonneg (le_min hk0.le (by positivity)) (hp0 s))
      hminle (hS.mul_left _)
  have e1 : ∑' s, StaticProphetSec.AR k s * p s = 1 - p k := by
    rw [← hSAR.sum_add_tsum_nat_add k]
    rw [Finset.sum_congr rfl (fun s hs => by rw [hAR_lt s (Finset.mem_range.mp hs), one_mul])]
    rw [tsum_congr (fun s => hAR_ge (s + k) (by omega))]
    have := hS.sum_add_tsum_nat_add (k + 1)
    rw [hsum.tsum_eq, Finset.sum_range_succ] at this
    have e : ∀ s, p (s + k + 1) = p (s + (k + 1)) := fun s => by ring_nf
    simp only [e]
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpm : p m = p (m + 1) := by
    rw [hsucc]; push_cast; field_simp
  have e2 : ∑' s : ℕ, min ((m + 1 : ℕ) : ℝ) s * p s = (m + 1 : ℕ) * (1 - p m) := by
    rw [← hSM.sum_add_tsum_nat_add (m + 1)]
    have hfin : ∑ s ∈ Finset.range (m + 1), min ((m + 1 : ℕ) : ℝ) s * p s
        = (m + 1 : ℕ) * ∑ j ∈ Finset.range m, p j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, min_eq_right (Nat.cast_nonneg _), zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [min_eq_right (by exact_mod_cast (by omega : j + 1 ≤ m + 1)), hsucc]
      push_cast; field_simp
    rw [hfin]
    rw [tsum_congr (fun s => by
      rw [min_eq_left (by exact_mod_cast (by omega : m + 1 ≤ s + (m + 1)))])]
    rw [tsum_mul_left]
    have := hS.sum_add_tsum_nat_add (m + 1)
    rw [hsum.tsum_eq, Finset.sum_range_succ] at this
    have h3 : ∑' i, p (i + (m + 1)) = 1 - ∑ x ∈ Finset.range m, p x - p m := by linarith
    rw [h3]; ring
  unfold StaticProphetSec.poisE
  have hh : ∀ s, h (m + 1) s * (poissonMeasure ((m + 1 : ℕ) : ℝ≥0)).real {s}
      = ((((m + 1 : ℕ) : ℝ) + 1) * (StaticProphetSec.AR (m + 1) s * p s)
          + min ((m + 1 : ℕ) : ℝ) s * p s) / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    intro s; unfold h; simp only [hpdef]; ring
  rw [tsum_congr hh, tsum_div_const, Summable.tsum_add (hSAR.mul_left _) hSM, tsum_mul_left, e1, e2,
    ← hpm]
  show _ = 1 - p (m + 1)
  rw [← hpm]
  field_simp
  ring

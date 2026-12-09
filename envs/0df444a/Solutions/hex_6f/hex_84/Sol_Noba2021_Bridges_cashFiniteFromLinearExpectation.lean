-- Prove2me | solution 1 for Noba2021.Bridges.cashFiniteFromLinearExpectation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:40.481729+00:00
-- url     : https://prove2.me/submissions/9bbd3ac0-814e-4d4d-a37f-fa81db239989

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_84.hex_fc.Thm_Noba2021_Bridges_cashCumulativeUnitBound
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q C : ℝ) (hq : 0 < q)
    (hB : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (A ((n:ℝ≥0)+1) ω) ∂P) ≤
      ENNReal.ofReal (C * ((n:ℝ) + 1))) :
    (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤ := by
  let g (n : ℕ) := Real.exp (-q*(n:ℝ))
  have hs : Summable (fun n : ℕ => g n * (C*((n:ℝ)+1))) := by
    have h₀ : Summable g := by
      simpa only [g,pow_zero,one_mul] using Real.summable_pow_mul_exp_neg_nat_mul 0 hq
    have h₁ : Summable (fun n : ℕ => (n:ℝ) * g n) := by
      simpa only [g,pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 hq
    refine ((h₁.add h₀).mul_left C).congr ?_
    intro n
    ring
  calc
    _ ≤ ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (g n) *
        ENNReal.ofReal (A ((n:ℝ≥0)+1) ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hreg] with ω ho
      exact Noba2021.Bridges.cashCumulativeUnitBound _ ho.1 ho.2.1 ho.2.2 q hq.le
    _ = ∑' n : ℕ, ENNReal.ofReal (g n) *
        (∫⁻ ω, ENNReal.ofReal (A ((n:ℝ≥0)+1) ω) ∂P) := by
      rw [lintegral_tsum]
      · congr 1
        funext n
        exact lintegral_const_mul _ (hm _).ennreal_ofReal
      · intro n
        exact (measurable_const.mul (hm _).ennreal_ofReal).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (g n * (C*((n:ℝ)+1))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
      exact hB n
    _ < ⊤ := hs.tsum_ofReal_lt_top

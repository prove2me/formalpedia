-- Prove2me | solution 1 for sublinearActualLadderPowerExcludesUpwardCreepingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:44:49.764573+00:00
-- url     : https://prove2.me/submissions/a274436a-b47b-4f8d-9835-c3fb6f6886dd

import Mathlib
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime L t w
        if τ = ⊤ then (0:ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ):ℂ) * κ a b))
    (C p : ℝ) (hp : p < 1)
    (hPow : ∀ r : ℝ, 0 < r → (κ 0 (r:ℂ)).re = C*r^p) :
    ∀ x : ℝ, 0 < x →
      Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x = 0 := by
  have hR : Tendsto (fun r : ℝ => r ^ (p-1)) atTop (𝓝 0) := by
    rw [show p-1 = -(1-p) by ring]
    first
    | exact tendsto_rpow_neg_atTop (sub_pos.mpr hp)
    | exact Real.tendsto_rpow_atTop_nhds_zero_of_neg (neg_lt_zero.mpr (sub_pos.mpr hp))
  have hLim : Tendsto (fun r : ℝ => (κ 0 (r:ℂ)).re/r) atTop (𝓝 0) := by
    have hh := hR.const_mul C
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [hPow r hr,Real.rpow_sub hr,Real.rpow_one,mul_div_assoc]
  intro x hx
  apply le_antisymm _ ENNReal.toReal_nonneg
  apply le_of_not_gt
  intro hC
  obtain ⟨v,hv,hvlim⟩ :=
    (Kyprianou.Ch07.upwardCreepingLadderDrift P X F L κ hX hNC hL hκ x hx).mp hC
  exact hv.ne' (tendsto_nhds_unique hvlim hLim)

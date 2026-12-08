-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveLipschitzOnIic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:26.118301+00:00
-- url     : https://prove2.me/submissions/6eba77a1-ab21-4d45-a6d6-0af1a44bce47

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (A : ℝ → ℝ) (hA : Monotone A) (hn : ∀ x, 0 ≤ A x) (R : ℝ) :
    LipschitzOnWith (Real.toNNReal (A R)) (Wbar A) (Iic R) := by
  have hI (u v : ℝ) : IntervalIntegrable A volume u v := hA.intervalIntegrable
  have hDelta (u v : ℝ) :
      Wbar A v-Wbar A u = ∫ s in u..v, A s := by
    have H := intervalIntegral.integral_add_adjacent_intervals (hI 0 u) (hI u v)
    dsimp [Wbar]
    linarith
  have hOrd (u v : ℝ) (h : u ≤ v) (hv : v ≤ R) :
      dist (Wbar A u) (Wbar A v) ≤ (A R)*dist u v := by
    have hi0 : 0 ≤ Wbar A v-Wbar A u := by
      rw [hDelta]
      exact intervalIntegral.integral_nonneg h (fun x _ => hn x)
    have hB : (∫ s in u..v, A s) ≤ ∫ _ in u..v, A R :=
      intervalIntegral.integral_mono_on h (hI _ _) (intervalIntegrable_const)
        (fun s hs => hA (hs.2.trans hv))
    rw [intervalIntegral.integral_const,smul_eq_mul,← hDelta] at hB
    rw [dist_comm,Real.dist_eq,abs_of_nonneg hi0,dist_comm u v,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr h)]
    simpa [mul_comm] using hB
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.coe_toNNReal _ (hn R)]
  rcases le_total u v with h|h
  · exact hOrd u v h hv
  · rw [dist_comm,dist_comm u v]
    exact hOrd v u h hu

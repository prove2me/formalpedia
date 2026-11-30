-- Prove2me | solution 1 for KeatingSnaith.cue_logAbsZ_clt
-- status  : ACCEPTED   (disprove)
-- author  : @Nickrobbins95
-- created : 2026-09-26T04:43:54.805681+00:00
-- url     : https://prove2.me/submissions/b0ff36c4-ad61-49a6-b6e7-e7755716d8dd

import Mathlib
import Definitions.hex_01.hex_57.Def_keating_snaith_cue

/-! Disproof of a3350a46 `KeatingSnaith.cue_logAbsZ_clt`.

The statement quantifies over all `a c : ℝ` with no hypothesis `a ≤ c`. For `a > c` the set
`Set.Icc a c` is empty, so the indicator vanishes and every `cueAverage` in the sequence is `0`.
But `gaussianMass a c` is an oriented interval integral, `(√(2π))⁻¹ * ∫ x in a..c, exp (-x²/2)`,
which is strictly negative when `a > c`. At `a = 1`, `c = 0` the constant sequence `0` would
have to converge to `gaussianMass 1 0 < 0`, which is impossible. -/

set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open scoped Real

theorem dpKS_a335_gm_neg : KeatingSnaith.gaussianMass 1 0 < 0 := by
  unfold KeatingSnaith.gaussianMass
  have hpos : 0 < ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).intervalIntegrable _ _
    · intro x _
      exact Real.exp_pos _
    · norm_num
  rw [intervalIntegral.integral_symm]
  have hs : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

theorem dpKS_a335_avg_zero (N : ℕ) (g : (Fin N → ℝ) → ℝ) :
    KeatingSnaith.cueAverage N
      (fun θ => Set.indicator (Set.Icc (1 : ℝ) 0) (fun _ => (1 : ℝ)) (g θ)) = 0 := by
  have hE : Set.Icc (1 : ℝ) 0 = ∅ := Set.Icc_eq_empty (by norm_num)
  rw [hE]
  simp [KeatingSnaith.cueAverage]

open KeatingSnaith in
theorem solution : ¬ (∀ (a c : ℝ),
    Tendsto (fun N : ℕ => cueAverage N (fun θ =>
        Set.indicator (Set.Icc a c) (fun _ => (1 : ℝ)) (logAbsZ N θ / cltScale N)))
      atTop (𝓝 (gaussianMass a c))) := by
  intro H
  have h := H 1 0
  have hz : (fun N : ℕ => cueAverage N (fun θ =>
      Set.indicator (Set.Icc (1 : ℝ) 0) (fun _ => (1 : ℝ)) (logAbsZ N θ / cltScale N)))
      = fun _ => (0 : ℝ) := by
    funext N
    exact dpKS_a335_avg_zero N _
  rw [hz] at h
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  linarith [dpKS_a335_gm_neg]


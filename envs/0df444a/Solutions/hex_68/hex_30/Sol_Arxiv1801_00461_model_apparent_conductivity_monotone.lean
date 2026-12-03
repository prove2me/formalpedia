-- Prove2me | solution 1 for Arxiv1801_00461.model_apparent_conductivity_monotone
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:37:45.356061+00:00
-- url     : https://prove2.me/submissions/7508fe4d-9893-4835-ba81-53e41f488b54

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_50.hex_d4.Thm_Arxiv1801_00461_model_case_x_pm_half

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (eps0 kappa : ℝ) (heps0 : 0 < eps0) (hkappa : 0 < kappa) :
    (∀ ω : ℝ, 0 < ω → (∃ v : ℝ, HasHilbert (omegaEpsDev eps0 kappa (-1 / 2)) ω v) ∧
      ∃ v : ℝ, HasHilbert (omegaEpsDev eps0 kappa (1 / 2)) ω v) ∧
    (∀ ω : ℝ, 0 < ω → appCondDevModel eps0 kappa (-1 / 2) ω < 0) ∧
    StrictMonoOn (appCondDevModel eps0 kappa (-1 / 2)) (Set.Ioi 0) ∧
    StrictAntiOn (appCondDevModel eps0 kappa (1 / 2)) (Set.Ioi 0) := by
  have hm15 := (model_case_x_pm_half eps0 kappa heps0 hkappa).2.2.2.2
  have hcond_neg : ∀ ω : ℝ, 0 < ω →
      appCondDevModel eps0 kappa (-1 / 2) ω = -(kappa / ω ^ (1 / 2 : ℝ)) := by
    intro ω hω
    unfold appCondDevModel hilbert
    rw [(hm15 ω hω).2.1.2.limUnder_eq]
  have hcond_pos : ∀ ω : ℝ, 0 < ω →
      appCondDevModel eps0 kappa (1 / 2) ω = kappa / ω ^ (3 / 2 : ℝ) := by
    intro ω hω
    unfold appCondDevModel hilbert
    rw [(hm15 ω hω).1.2.limUnder_eq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω hω
    exact ⟨⟨_, (hm15 ω hω).2.1⟩, ⟨_, (hm15 ω hω).1⟩⟩
  · intro ω hω
    rw [hcond_neg ω hω]
    have : 0 < kappa / ω ^ (1 / 2 : ℝ) := div_pos hkappa (Real.rpow_pos_of_pos hω _)
    linarith
  · intro a ha b hb hab
    rw [hcond_neg a ha, hcond_neg b hb]
    have hpow : a ^ (1 / 2 : ℝ) < b ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow ha.le hab (by norm_num)
    have hdiv : kappa / b ^ (1 / 2 : ℝ) < kappa / a ^ (1 / 2 : ℝ) :=
      div_lt_div_of_pos_left hkappa (Real.rpow_pos_of_pos ha _) hpow
    linarith
  · intro a ha b hb hab
    rw [hcond_pos a ha, hcond_pos b hb]
    have hpow : a ^ (3 / 2 : ℝ) < b ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow ha.le hab (by norm_num)
    exact div_lt_div_of_pos_left hkappa (Real.rpow_pos_of_pos ha _) hpow

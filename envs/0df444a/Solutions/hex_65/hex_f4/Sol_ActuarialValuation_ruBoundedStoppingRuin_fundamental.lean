-- Prove2me | solution 1 for ActuarialValuation.ruBoundedStoppingRuin_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T17:31:29.457459+00:00
-- url     : https://prove2.me/submissions/c3660e13-731d-4e9d-b5cc-42a3d6032c73

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Definitions.hex_c3.hex_b1.Def_actuarial_ruRuinProbability
import Definitions.hex_07.hex_1a.Def_actuarial_ruSurplus
import Definitions.hex_b0.hex_c6.Def_actuarial_ruFiniteRuinBound
import Definitions.hex_f0.hex_a1.Def_actuarial_ruStoppedIncrementMean
import Definitions.hex_d1.hex_18.Def_actuarial_ruExponentialSurplus
import Definitions.hex_75.hex_ed.Def_actuarial_ruTerminalExponentialMean
import Definitions.hex_bd.hex_00.Def_actuarial_ruMean
import Definitions.hex_b5.hex_ed.Def_actuarial_ruStopped
import Definitions.hex_b3.hex_3a.Def_actuarial_ruExpectedStopped
import Definitions.hex_b4.hex_ca.Def_actuarial_ruExponential

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution {m : ℕ} (p : Fin m → ℝ) (u R : ℝ) (G : ℕ → Fin m → ℝ)
    (τ : Fin m → ℕ) (N : ℕ) (hτ : ∀ ω, τ ω ≤ N) (hp : ∀ ω, 0≤p ω) (hn : (∑ ω : Fin m, p ω)=1) (hR : 0<R)
    (hinc : ∀ k ∈ Finset.range N, ruStoppedIncrementMean p (ruExponentialSurplus u R G) τ k ≤ 0) :
    ruRuinProbability p (fun ω => ruSurplus u G (τ ω) ω < 0) ≤ ruFiniteRuinBound R u := by

  have hev : ruRuinProbability p (fun ω => ruSurplus u G (τ ω) ω < 0)
      ≤ ruTerminalExponentialMean p R (fun ω => ruSurplus u G (τ ω) ω) := by
    unfold ruRuinProbability ruTerminalExponentialMean ruMean ruExponential
    apply Finset.sum_le_sum
    intro ω hω
    by_cases h : ruSurplus u G (τ ω) ω < 0
    · simp only [h, if_true]
      have h3 : R * ruSurplus u G (τ ω) ω < 0 := mul_neg_of_pos_of_neg hR h
      have ege : (1 : ℝ) ≤ Real.exp (-R * ruSurplus u G (τ ω) ω) := by
        have h2 := Real.add_one_le_exp (-R * ruSurplus u G (τ ω) ω)
        nlinarith
      calc p ω = p ω * 1 := (mul_one _).symm
        _ ≤ p ω * Real.exp (-R * ruSurplus u G (τ ω) ω) :=
            mul_le_mul_of_nonneg_left ege (hp ω)
    · simp only [h, if_false]
      exact mul_nonneg (hp ω) (le_of_lt (Real.exp_pos _))

  have hsuperPart : ruTerminalExponentialMean p R (fun ω => ruSurplus u G (τ ω) ω)
      ≤ ruFiniteRuinBound R u := by
    have hsuper : ruExpectedStopped p (ruExponentialSurplus u R G) τ N
        ≤ ruMean p ((ruExponentialSurplus u R G) 0) := by
      have htel : ∀ N : ℕ,
          ruExpectedStopped p (ruExponentialSurplus u R G) τ N
            = ruExpectedStopped p (ruExponentialSurplus u R G) τ 0
              + ∑ k ∈ Finset.range N,
                ruStoppedIncrementMean p (ruExponentialSurplus u R G) τ k := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          have hbal : ruExpectedStopped p (ruExponentialSurplus u R G) τ (n+1)
              = ruExpectedStopped p (ruExponentialSurplus u R G) τ n
                + ruStoppedIncrementMean p (ruExponentialSurplus u R G) τ n := by
            unfold ruExpectedStopped ruStoppedIncrementMean ruMean
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro ω hω
            ring
          rw [hbal, ih, Finset.sum_range_succ]
          ring
      have h0 : ruExpectedStopped p (ruExponentialSurplus u R G) τ 0
          = ruMean p ((ruExponentialSurplus u R G) 0) := by
        unfold ruExpectedStopped ruMean
        apply Finset.sum_congr rfl
        intro ω hω
        congr 1
        try (simp [ruStopped])
      have hsum : ∑ k ∈ Finset.range N,
          ruStoppedIncrementMean p (ruExponentialSurplus u R G) τ k ≤ 0 :=
        Finset.sum_nonpos (fun k hk => hinc k hk)
      rw [htel N, h0]
      linarith
    have hfreeze : ruTerminalExponentialMean p R (fun ω => ruSurplus u G (τ ω) ω)
        = ruExpectedStopped p (ruExponentialSurplus u R G) τ N := by
      unfold ruTerminalExponentialMean ruExpectedStopped ruMean
      apply Finset.sum_congr rfl
      intro ω hω
      have hτω : τ ω ≤ N := hτ ω
      have hmin : min N (τ ω) = τ ω := by omega
      simp only [ruStopped, ruExponentialSurplus, ruExponential, hmin]
    have hinit : ruMean p ((ruExponentialSurplus u R G) 0)
        = ruFiniteRuinBound R u := by
      unfold ruMean ruExponentialSurplus ruExponential ruFiniteRuinBound
      have e0 : ∀ ω ∈ Finset.univ,
          p ω * Real.exp (-R * ruSurplus u G 0 ω)
            = Real.exp (-R * u) * p ω := by
        intro ω _
        have s0 : ruSurplus u G 0 ω = u := by
          unfold ruSurplus
          simp
        rw [s0]
        ring
      have step1 : (∑ ω : Fin m, p ω * Real.exp (-R * ruSurplus u G 0 ω))
          = ∑ ω : Fin m, Real.exp (-R * u) * p ω := Finset.sum_congr rfl e0
      have step2 : (∑ ω : Fin m, Real.exp (-R * u) * p ω)
          = Real.exp (-R * u) * ∑ ω : Fin m, p ω := (Finset.mul_sum _ _ _).symm
      have step3 : Real.exp (-R * u) * ∑ ω : Fin m, p ω
          = Real.exp (-R * u) := by
        rw [hn, mul_one]
      exact step1.trans (step2.trans step3)
    rw [hfreeze]
    exact le_trans hsuper (le_of_eq hinit)

  exact le_trans hev hsuperPart

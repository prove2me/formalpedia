-- Prove2me | solution 1 for MasulloRH.regularized_initial_identity
-- status  : ACCEPTED   (prove)
-- author  : @davidloeffler
-- created : 2026-11-20T21:37:10.565937+00:00
-- url     : https://prove2.me/submissions/270062f2-0e4a-47b4-a3cc-8e1e5d6ff4f9

import Theorems.hex_88.hex_a2.Thm_MasulloRH_trace_formula_rational
import Theorems.hex_46.hex_b5.Thm_MasulloRH_regularized_test_admissible
import Theorems.hex_6e.hex_d8.Thm_MasulloRH_regularized_mellin_limit
import Theorems.hex_5b.hex_bf.Thm_MasulloRH_regularized_prime_limit
import Theorems.hex_70.hex_9b.Thm_MasulloRH_regularized_arch_limit
import Theorems.hex_ff.hex_49.Thm_MasulloRH_regularized_spectral_limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

open MasulloRH Filter
open scoped Topology

/-- Apply the trace formula to each cutoff and pass to the four explicit limits. -/
theorem solution (α : ℝ) (hα : 0 < α) (hαsmall : α < 1 / 2)
    (s : ℂ) (hs : (3 / 2 : ℝ) < s.re) :
    regularizedTraceRHS α s = zetaLogDeriv s := by
  have hplus := regularized_mellin_limit s (1 / 2)
    (by norm_num; linarith) (by norm_num)
  have hminus := regularized_mellin_limit s (-1 / 2)
    (by norm_num; linarith) (by norm_num)
  have hpolar : Tendsto (fun n : ℕ => cutoffPolar n s) atTop
      (𝓝 (regularizedPolar s)) := by
    convert hplus.add hminus using 1 <;>
      simp only [cutoffPolar, regularizedPolar] <;> congr 2 <;> ring
  have hleft := (regularized_arch_limit s hs).add (regularized_prime_limit s hs)
  have hright := hpolar.sub (regularized_spectral_limit α hα hαsmall s hs)
  have heq : (fun n : ℕ => cutoffArch n s + cutoffPrime n s) =
      (fun n : ℕ => cutoffPolar n s - cutoffSpectral α n s) := by
    funext n
    exact (trace_formula_rational α hα (regularizedTraceTest n s)
      (regularized_test_admissible n s)).2.2.2
  rw [heq] at hleft
  have hlimit := tendsto_nhds_unique hleft hright
  unfold regularizedTraceRHS
  linear_combination hlimit

-- Prove2me | solution 3 for Riemann_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Abhishek Anand
-- created : 2026-11-20T23:34:32.111742+00:00
-- url     : https://prove2.me/submissions/196151be-66a4-49c3-b088-86434668d91f

import Theorems.hex_2b.hex_ae.Thm_MasulloRH_regularized_initial_identity_full_strip
import Theorems.hex_3b.hex_f0.Thm_MasulloRH_regularized_trace_scalar_lower_bound
import Theorems.hex_0a.hex_35.Thm_MasulloRH_single_resolvent_test

open MasulloRH

theorem solution :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  intro s h0 h1 hz
  by_contra hoff
  let α : ℝ := |s.re - 1 / 2|
  have hα : 0 < α := abs_pos.mpr (sub_ne_zero.mpr hoff)
  have hsmall : α < 1 / 2 := by
    change |s.re - 1 / 2| < 1 / 2
    rw [abs_lt]
    constructor <;> linarith
  have htest := regularized_trace_scalar_lower_bound α hα hsmall
  rw [← regularized_initial_identity_full_strip 3 (by norm_num)] at htest
  let z : ZetaZerosInTraceStrip (1/2) := ⟨s, hz, h0, h1, hsmall⟩
  exact (lt_irrefl α) ((single_resolvent_test α).mp htest z)

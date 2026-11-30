-- Prove2me | solution 1 for Kyprianou.Ch05.cumulativeFiniteFromInfinityAsymptotic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:56:28.246253+00:00
-- url     : https://prove2.me/submissions/e2a2c5c1-03c9-42e1-98f9-b37b45a5a38f

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Eventual positive finite mass bounds the measure of each fixed interval. -/
theorem solution (U : Measure Real) (D : Real → Real)
    (hD : ∀ x : Real, 0 < x → 0 < D x)
    (h : Tendsto (fun x => (U (Icc 0 x)).toReal/D x) atTop (nhds 1)) :
    ∀ b : Real, U (Icc 0 b) < ⊤ := by
  intro b
  have hp : ∀ᶠ x : Real in atTop, 0 < (U (Icc 0 x)).toReal/D x :=
    h.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨x,hx,hbx⟩ := (hp.and (eventually_ge_atTop b)).exists
  have hf : U (Icc 0 x) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top, zero_div] at hx
    exact (lt_irrefl 0) hx
  exact (measure_mono (Icc_subset_Icc_right hbx)).trans_lt (lt_top_iff_ne_top.mpr hf)

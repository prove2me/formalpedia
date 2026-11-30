-- Prove2me | solution 1 for Section4.LSeriesPositivity.positive_of_exists_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:16.86394+00:00
-- url     : https://prove2.me/submissions/ef68a30c-313d-4a08-a35e-b3dd4be35ba1

import Mathlib.NumberTheory.LSeries.Positivity
import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity

set_option autoImplicit false
open Filter Set
open scoped ComplexOrder
open Section4 Section4.LSeriesPositivity
namespace Section4.LSeriesPositivity
theorem _root_.solution {a : ℕ → ℂ} (ha₀ : 0 ≤ a)
    (ha_pos : ∃ n, n ≠ 0 ∧ 0 < a n) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    0 < _root_.LSeries a x := by
  obtain ⟨n, hn, han⟩ := ha_pos
  rw [_root_.LSeries]
  refine Summable.tsum_pos ?_ (fun m ↦ LSeries.term_nonneg (ha₀ m) x) n
    (LSeries.term_pos hn han x)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re <| by
    simpa only [Complex.ofReal_re] using hx
end Section4.LSeriesPositivity

-- Prove2me | solution 1 for Kyprianou.Ch09.positiveFixedNegativeTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:49:11.845483+00:00
-- url     : https://prove2.me/submissions/ff6f0843-97a5-4090-876d-97c5e203ec76

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Archimedean.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (h : ¬ ∀ᵐ ω ∂P, 0 ≤ Z ω) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < P {ω | Z ω < -ε} := by
  by_contra hbad
  have hn (n : ℕ) : ∀ᵐ ω ∂P, -(1 / ((n : ℝ) + 1)) ≤ Z ω := by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hm : P {ω | Z ω < -ε} = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt (fun hp => hbad ⟨ε,hε,hp⟩))
    exact ae_iff.2 (by simpa only [not_le] using hm)
  apply h
  filter_upwards [ae_all_iff.2 hn] with ω hω
  by_contra hneg
  have hp : 0 < -Z ω := neg_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  linarith [hω n]

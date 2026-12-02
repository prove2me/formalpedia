-- Prove2me | solution 1 for DeGiorgi.exists_halfBall_cover_by_eighth_balls
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:51.315441+00:00
-- url     : https://prove2.me/submissions/022be235-401e-4194-beb5-9dd1d31300ff

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Theorems.hex_6d.hex_7e.Thm_DeGiorgi_exists_finite_inner_ball_cover_with_card

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {d : ℕ} [NeZero d] :
    ∃ t : Finset (EuclideanSpace ℝ (Fin d)),
      t.card ≤ 17 ^ d ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 : ℝ) ⊆
        ⋃ c ∈ t, Metric.ball c (1 / 8 : ℝ) ∧
      (∀ c ∈ t,
        Metric.closedBall c (1 / 4 : ℝ) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨t, htcard, _, hcover, hbuffer⟩ :=
    exists_finite_inner_ball_cover_with_card
      (d := d) (x₀ := (0 : EuclideanSpace ℝ (Fin d)))
      (r := (1 / 2 : ℝ)) (ρ := (1 / 8 : ℝ)) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hpow :
      ((4 * (1 / 2 : ℝ) / (1 / 8 : ℝ) + 1) ^ d) = ((17 ^ d : ℕ) : ℝ) := by
    norm_num [Nat.cast_pow]
  have hceil :
      Nat.ceil ((4 * (1 / 2 : ℝ) / (1 / 8 : ℝ) + 1) ^ d) ≤ 17 ^ d := by
    rw [hpow, Nat.ceil_natCast]
  refine ⟨t, htcard.trans hceil, hcover, ?_⟩
  intro c hc
  convert hbuffer c hc using 1
  norm_num
end DeGiorgi

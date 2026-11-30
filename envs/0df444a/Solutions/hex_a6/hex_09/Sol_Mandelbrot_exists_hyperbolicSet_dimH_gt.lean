-- Prove2me | solution 1 for Mandelbrot.exists_hyperbolicSet_dimH_gt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-11-28T20:55:17.277517+00:00
-- url     : https://prove2.me/submissions/68c938c3-c37a-47d7-a4ea-ff3be80d4b85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8f.hex_17.Def_mandelbrot_sets
import Definitions.hex_31.hex_23.Def_mandelbrot_hyperbolic_sets
import Theorems.hex_6e.hex_9b.Thm_Mandelbrot_quarter_parabolic_frontier
import Theorems.hex_46.hex_b6.Thm_Mandelbrot_exists_frontier_hyperbolicSet_dimH_gt_of_parabolic_fixed
open Topology Set Function Filter Bornology Metric MeasureTheory

theorem solution (d : ENNReal) (hd : d < 2) :
    ∃ c ∈ frontier Mandelbrot.mandelbrotSet, ∃ K : Set ℂ,
      Mandelbrot.IsHyperbolicSet c K ∧ d < dimH K := by
  obtain ⟨-, ζ, hfix, hmult⟩ := Mandelbrot.quarter_parabolic_frontier
  obtain ⟨r, hr0, hdlt, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  have h2ne : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hr2' : r < 2 := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal hr0 h2ne).1 hr2
    rwa [ENNReal.toReal_ofNat] at h
  have hrpos : 0 < r := by
    by_contra hcon
    push_neg at hcon
    have h0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos hcon
    rw [h0] at hdlt
    exact absurd hdlt (not_lt.2 zero_le)
  set ε : ℝ := 2 - r with heps
  have hε0 : 0 < ε := by rw [heps]; linarith
  have hε2 : ε < 2 := by rw [heps]; linarith
  obtain ⟨c, hc, -, K, hK, hdim⟩ :=
    Mandelbrot.exists_frontier_hyperbolicSet_dimH_gt_of_parabolic_fixed
      (1 / 4 : ℂ) ζ hfix hmult ε hε0 hε2 1 one_pos
  refine ⟨c, hc, K, hK, ?_⟩
  have hre : 2 - ε = r := by rw [heps]; ring
  calc d < ENNReal.ofReal r := hdlt
    _ = ENNReal.ofReal (2 - ε) := by rw [hre]
    _ < dimH K := hdim


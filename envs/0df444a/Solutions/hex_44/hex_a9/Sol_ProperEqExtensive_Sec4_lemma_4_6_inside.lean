-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_6_inside
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:51:05.449345+00:00
-- url     : https://prove2.me/submissions/e9a1cea2-51f2-417a-b320-fa023b7e338b

import Mathlib
import Theorems.hex_a7.hex_3d.Thm_ProperEqExtensive_L46_slot_step
import Theorems.hex_74.hex_67.Thm_ProperEqExtensive_Sec4_lemma_4_6_window

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_inside' (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d))
    (x lσ ls ls' y mσ ms ms' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls)
    (g1 : y ≤ N * mσ) (g2 : mσ ≤ y) (gS : mσ / (2 * N * d) < ms) (g3 : ms ≤ mσ)
    (g4 : ms / 2 ≤ ms') (g5 : ms' ≤ 2 * ms) (hy : 0 ≤ y)
    (hxy : x ≤ εh * y) : ls' ≤ ε * ms' := by
  obtain ⟨-, hup⟩ := lemma_4_6_window N d hN hd x lσ ls ls' h1 h2 hS h3 h4 h5
  obtain ⟨hlow, -⟩ := lemma_4_6_window N d hN hd y mσ ms ms' g1 g2 gS g3 g4 g5
  exact ProperEqExtensive.L46.slot_step N d hN hd ε εh ls' ms' x y hy hεh0 hup hlow hxy hεε

end ProperEqExtensive.Sec4

theorem solution (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d))
    (x lσ ls ls' y mσ ms ms' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls)
    (g1 : y ≤ N * mσ) (g2 : mσ ≤ y) (gS : mσ / (2 * N * d) < ms) (g3 : ms ≤ mσ)
    (g4 : ms / 2 ≤ ms') (g5 : ms' ≤ 2 * ms) (hy : 0 ≤ y)
    (hxy : x ≤ εh * y) : ls' ≤ ε * ms' :=
  ProperEqExtensive.Sec4.lemma_4_6_inside' N d hN hd ε εh hεh0 hεε x lσ ls ls' y mσ ms ms'
    h1 h2 hS h3 h4 h5 g1 g2 gS g3 g4 g5 hy hxy

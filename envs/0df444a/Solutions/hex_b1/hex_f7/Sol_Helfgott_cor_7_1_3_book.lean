-- Prove2me | solution 1 for Helfgott.cor_7_1_3_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T01:06:21.58251+00:00
-- url     : https://prove2.me/submissions/b3047aa1-7dae-4ad8-b511-69bff1b08471
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Theorems.hex_f1.hex_69.Thm_Helfgott_cor_7_1_3_q_one_book
import Theorems.hex_03.hex_7c.Thm_Helfgott_cor_7_1_3_q_ge_two_book
open MeasureTheory FourierTransform
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

open Helfgott

theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ 300000)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        (if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0)‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rcases eq_or_lt_of_le hq1 with heq | hlt
  · subst heq
    have hδ' : |δ| ≤ (1200000 : ℝ) := by
      have h := hδ
      norm_num at h ⊢
      exact h
    rw [if_pos rfl]
    have hmain := cor_7_1_3_q_one_book (y := y) hy χ hχ hδ'
    simpa using hmain
  · have hq2 : 2 ≤ q := hlt
    rw [if_neg (by omega)]
    have hmain := cor_7_1_3_q_ge_two_book (y := y) (q := q) hy hq2 hq χ hχ hδ
    simpa using hmain

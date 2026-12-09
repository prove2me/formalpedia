-- Prove2me | solution 2 for Helfgott.cor_7_1_3_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:57:14.42569+00:00
-- url     : https://prove2.me/submissions/d64a6b85-1e92-4bf4-ae0a-21fb65788bad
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

open Helfgott in
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ 300000)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        (if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0)‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by
  rcases eq_or_ne q 1 with hq1 | hq1
  · subst hq1
    rw [if_pos rfl]
    have hd : |δ| ≤ (1200000 : ℝ) := by
      have he : (4 : ℝ) * 300000 / ((1 : ℕ) : ℝ) = 1200000 := by norm_num
      linarith [hδ, he]
    have hres := cor_7_1_3_q_one_book hy χ hχ hd
    simpa using hres
  · have hq2 : 2 ≤ q := by
      have hq0 : q ≠ 0 := NeZero.ne q
      omega
    rw [if_neg hq1, sub_zero]
    exact cor_7_1_3_q_ge_two_book hy hq2 hq χ hχ hδ

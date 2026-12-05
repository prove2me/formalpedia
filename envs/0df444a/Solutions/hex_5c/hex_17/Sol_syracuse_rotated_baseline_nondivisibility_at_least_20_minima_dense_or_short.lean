-- Prove2me | solution 1 for syracuse_rotated_baseline_nondivisibility_at_least_20_minima_dense_or_short
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T04:41:48.76975+00:00
-- url     : https://prove2.me/submissions/89065311-3382-416e-a47f-bb199845e77e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_1b.hex_0e.Thm_syracuse_rotated_baseline_nondivisibility_exactly_20_minima
import Theorems.hex_7f.hex_36.Thm_syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 20 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hdense : w.length < 2 ^ 56 ∨ w.length < 2 ^ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  rcases Nat.eq_or_lt_of_le hMany with h | h
  · exact syracuse_rotated_baseline_nondivisibility_exactly_20_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline h.symm
  · exact syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline h hdense

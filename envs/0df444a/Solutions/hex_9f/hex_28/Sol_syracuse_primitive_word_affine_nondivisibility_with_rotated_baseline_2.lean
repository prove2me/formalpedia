-- Prove2me | solution 2 for syracuse_primitive_word_affine_nondivisibility_with_rotated_baseline
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T20:18:23.840015+00:00
-- url     : https://prove2.me/submissions/a1d8ea44-5106-4b7e-a3b8-ec2e554fd6dc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_f9.hex_35.Thm_syracuse_rotated_baseline_nondivisibility_at_most_18_minima
import Theorems.hex_89.hex_43.Thm_syracuse_rotated_baseline_nondivisibility_at_least_19_minima

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d)) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  by_cases h : (w.filter (fun a => 2 ≤ a)).length ≤ 18
  · exact syracuse_rotated_baseline_nondivisibility_at_most_18_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline h
  · exact syracuse_rotated_baseline_nondivisibility_at_least_19_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline (by omega)

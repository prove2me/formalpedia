-- Prove2me | solution 1 for syracuse_rotated_baseline_nondivisibility_at_least_19_minima
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:09:31.495238+00:00
-- url     : https://prove2.me/submissions/0067d7e5-abef-468e-88b4-fde97347f855
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_eb.hex_7f.Thm_syracuse_rotated_baseline_nondivisibility_exactly_19_minima
import Theorems.hex_5a.hex_bb.Thm_syracuse_rotated_baseline_nondivisibility_at_least_20_minima

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 19 ≤ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  by_cases h : (w.filter (fun a => 2 ≤ a)).length = 19
  · exact syracuse_rotated_baseline_nondivisibility_exactly_19_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline h
  · exact syracuse_rotated_baseline_nondivisibility_at_least_20_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline (by omega)

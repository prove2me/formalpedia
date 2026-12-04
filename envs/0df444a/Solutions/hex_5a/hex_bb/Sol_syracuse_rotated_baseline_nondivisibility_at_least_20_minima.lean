-- Prove2me | solution 1 for syracuse_rotated_baseline_nondivisibility_at_least_20_minima
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:09:54.434399+00:00
-- url     : https://prove2.me/submissions/61d711fa-3e4f-4a89-859e-35d253a209fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_55.hex_f0.Thm_syracuse_rotated_baseline_nondivisibility_log_sparse_minima
import Theorems.hex_5c.hex_17.Thm_syracuse_rotated_baseline_nondivisibility_at_least_20_minima_dense_or_short

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 20 ≤ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  by_cases h : 2 ^ 56 ≤ w.length ∧ 2 ^ (w.filter (fun a => 2 ≤ a)).length ≤ w.length
  · exact syracuse_rotated_baseline_nondivisibility_log_sparse_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline h
  · refine syracuse_rotated_baseline_nondivisibility_at_least_20_minima_dense_or_short w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline hMany ?_
    by_cases h1 : 2 ^ 56 ≤ w.length
    · exact Or.inr (not_le.mp (fun h2 => h ⟨h1, h2⟩))
    · exact Or.inl (not_le.mp h1)

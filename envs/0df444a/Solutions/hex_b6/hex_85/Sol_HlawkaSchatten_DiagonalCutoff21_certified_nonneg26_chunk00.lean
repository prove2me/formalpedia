-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff21.certified_nonneg26_chunk00
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:36:14.045379+00:00
-- url     : https://prove2.me/submissions/9bba2cc7-5ba9-46f1-8459-1e4f955776eb

import Theorems.hex_f1.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_310
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Mathlib.Tactic.Linarith
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem solution :
    ∀ p : ℝ, (26 : ℝ) ≤ p → p ≤ (27 : ℝ) →
    ∀ X : Fin 3 → Fin 3 → ℝ,
      (∀ i, -(1183/1000 : ℝ) ≤ X i i ∧ X i i ≤ -(477/1000 : ℝ)) →
      (∀ j i, j ≠ i → (3/4 : ℝ) ≤ X j i ∧ X j i ≤ (1183/1000 : ℝ)) →
      lpNorm p (X 0) + lpNorm p (X 1) + lpNorm p (X 2) = 3 →
      lpNorm p (X 0 + X 1 + X 2) < (591/500 : ℝ) →
      pairGapSum (lpNorm p) (X 0) (X 1) (X 2) < 2 / ((443/1000 : ℝ)*p) →
      0 ≤ tripleDeficit p (cyclicConstant p) X := by
  intro p hp _ X _ _ _ _ _
  have hc := (HlawkaSchatten.DiagonalCutoff4.cutoff_310 p (by linarith only [hp])).1 3
  have hr : HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
    intro x y z
    simpa only [tripleGap, pairGapSum, pairGap, lpNorm, Pi.add_apply, ← Complex.ofReal_add,
      Complex.norm_real] using hc (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) (fun i => (z i : ℂ))
  have h := hr (X 0) (X 1) (X 2)
  unfold tripleGap pairGapSum pairGap at h
  unfold tripleDeficit hlawkaDeficit
  linarith only [h]

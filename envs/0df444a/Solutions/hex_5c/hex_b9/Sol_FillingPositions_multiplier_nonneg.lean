-- Prove2me | solution 1 for FillingPositions.multiplier_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:34:30.429777+00:00
-- url     : https://prove2.me/submissions/620c4bc5-ed41-40bc-a7f7-08046d2554aa

import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity
open FillingPositions Finset
theorem solution {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (hc : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (i j : Fin N) :
    0 ≤ icMultiplier f i j := by
  unfold icMultiplier
  split
  · apply div_nonneg (hf.1 j).le
    exact sum_nonneg (fun t _ => (hf.1 t).le)
  split
  · rename_i h
    let l : Fin N := ⟨i.val - 1, by omega⟩
    let r : Fin N := ⟨i.val + 1, by omega⟩
    have hl : (l.val : ℝ) = i.val - 1 := by dsimp [l]; rw [Nat.cast_sub h.2.1]; simp
    have hr : (r.val : ℝ) = i.val + 1 := by simp [r]
    have hm := hc l r i (1/2) (by norm_num) (by norm_num) (by
      unfold gridPt
      rw [hl, hr]
      ring)
    apply mul_nonneg (hf.1 j).le
    change 0 ≤ 1 / cdf f l.val - 2 / cdf f i.val + 1 / cdf f r.val
    dsimp only at hm
    simp only [div_eq_mul_inv, one_mul] at hm ⊢
    linarith
  · rfl

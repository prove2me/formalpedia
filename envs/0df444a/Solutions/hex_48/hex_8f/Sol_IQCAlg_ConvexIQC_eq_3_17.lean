-- Prove2me | solution 1 for IQCAlg.ConvexIQC.eq_3_17
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:28.60169+00:00
-- url     : https://prove2.me/submissions/2076b1a5-2285-4afa-a785-5c695f474314

import Definitions.hex_37.hex_88.Def_IQCAlg_ConvexIQC_Setting
import Theorems.hex_8c.hex_b2.Thm_IQCAlg_ConvexIQC_eq_3_18

open scoped InnerProductSpace
open IQCAlg.ConvexIQC

-- Conditional reduction to the platform's still-Open off-by-one estimate.
theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) (ys : E d)
    (h0 : gradient f ys = 0) :
    ∀ (y : ℕ → E d) (k : ℕ), qTerm f ys m L (y k) ≤ sTerm f m L y ys k := by
  intro y k
  have h := IQCAlg.ConvexIQC.eq_3_18 f m L hf ys h0
    (fun n => if n = 0 then ys else y k) 0
  simpa [pTerm, sTerm, ut, yt, qTerm, gFun, gGrad, h0] using h

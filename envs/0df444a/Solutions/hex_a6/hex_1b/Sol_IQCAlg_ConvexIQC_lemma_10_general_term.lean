-- Prove2me | solution 1 for IQCAlg.ConvexIQC.lemma_10_general_term
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:05.367504+00:00
-- url     : https://prove2.me/submissions/35156e07-7663-4998-bb73-5ed82c77548e

import Definitions.hex_37.hex_88.Def_IQCAlg_ConvexIQC_Setting
import Theorems.hex_8c.hex_b2.Thm_IQCAlg_ConvexIQC_eq_3_18

open scoped InnerProductSpace
open IQCAlg.ConvexIQC

-- Conditional reduction: the imported off-by-one estimate is still Open.
-- This file proves the weighted statement assuming that named platform lemma.
theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) (ys : E d)
    (h0 : gradient f ys = 0) (ρbar : ℝ) (hρbar0 : 0 ≤ ρbar) (hρbar1 : ρbar ≤ 1) :
    ∀ (y : ℕ → E d) (k : ℕ),
      wTerm f m L ρbar y ys k
          = (1 - ρbar ^ 2) * sTerm f m L y ys (k + 1) + ρbar ^ 2 * pTerm f m L y ys k ∧
        qTerm f ys m L (y (k + 1)) - ρbar ^ 2 * qTerm f ys m L (y k)
          ≤ wTerm f m L ρbar y ys k := by
  intro y k
  have hp := IQCAlg.ConvexIQC.eq_3_18 f m L hf ys h0 y k
  have hs : qTerm f ys m L (y (k + 1)) ≤ sTerm f m L y ys (k + 1) := by
    have h := IQCAlg.ConvexIQC.eq_3_18 f m L hf ys h0
      (fun n => if n = 0 then ys else y (k + 1)) 0
    simpa [pTerm, sTerm, ut, yt, qTerm, gFun, gGrad, h0] using h
  have heq : wTerm f m L ρbar y ys k
      = (1 - ρbar ^ 2) * sTerm f m L y ys (k + 1)
        + ρbar ^ 2 * pTerm f m L y ys k := by
    simp only [wTerm, pTerm, sTerm, inner_sub_right, inner_smul_right]
    ring
  refine ⟨heq, ?_⟩
  have hw : 0 ≤ 1 - ρbar ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρbar1) (add_nonneg hρbar0 zero_le_one)]
  calc
    qTerm f ys m L (y (k + 1)) - ρbar ^ 2 * qTerm f ys m L (y k)
        = (1 - ρbar ^ 2) * qTerm f ys m L (y (k + 1))
          + ρbar ^ 2 * (qTerm f ys m L (y (k + 1)) - qTerm f ys m L (y k)) := by ring
    _ ≤ (1 - ρbar ^ 2) * sTerm f m L y ys (k + 1)
          + ρbar ^ 2 * pTerm f m L y ys k :=
      add_le_add (mul_le_mul_of_nonneg_left hs hw)
        (mul_le_mul_of_nonneg_left hp (sq_nonneg ρbar))
    _ = wTerm f m L ρbar y ys k := heq.symm

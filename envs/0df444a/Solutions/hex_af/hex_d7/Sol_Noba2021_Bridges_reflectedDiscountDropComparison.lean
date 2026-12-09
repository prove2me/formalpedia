-- Prove2me | solution 1 for Noba2021.Bridges.reflectedDiscountDropComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:58:01.095225+00:00
-- url     : https://prove2.me/submissions/88f26467-9ef9-4f6c-9b66-0467512d239b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 ≤ q)
    (Cx Cy Dx Dy Ua Ub Vb : WithTop ℝ≥0)
    (hD : Dx ≤ Dy) (hu : Ua ≤ Ub) (hv : Vb ≤ Ub)
    (hhit : Dx < Ua → Cx = Dx ∧ Cy ≤ Dy)
    (hmiss : ¬ Dx < Ua → Cx = Cy) :
    disc q Cx-disc q Cy ≤
      (if Dx < Ub then disc q Dx else 0)-(if Dy < Vb then disc q Dy else 0) := by
  obtain ⟨hm,hb,_⟩ := Noba2021.Bridges.discountedTwoExitOrder q hq
  have H (h : Dy < Vb) : Dx < Ub := hD.trans_lt (h.trans_le hv)
  by_cases hx : Dx < Ub
  · rw [if_pos hx]
    by_cases hy : Dy < Vb
    · rw [if_pos hy]
      by_cases ha : Dx < Ua
      · obtain ⟨he,hc⟩ := hhit ha
        rw [he]
        exact sub_le_sub_left (hm hc) _
      · rw [hmiss ha,sub_self]
        exact sub_nonneg.mpr (hm hD)
    · rw [if_neg hy,sub_zero]
      by_cases ha : Dx < Ua
      · rw [(hhit ha).1]
        linarith [(hb Cy).1]
      · rw [hmiss ha,sub_self]
        exact (hb Dx).1
  · rw [if_neg hx, if_neg (fun h => hx (H h)),hmiss (fun h => hx (h.trans_le hu))]
    simp

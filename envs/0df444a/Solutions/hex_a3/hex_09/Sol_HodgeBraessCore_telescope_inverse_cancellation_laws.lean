-- Prove2me | solution 1 for HodgeBraessCore.telescope_inverse_cancellation_laws
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:58:11.612971+00:00
-- url     : https://prove2.me/submissions/b7807c08-3260-40f7-af32-303aaa71ba6e

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (q y S SL SR : Int) :
    (q * y + q * S) - q * S = q * y ∧
    q * (-S) - (-y - q * S) = y ∧
    q * (-SR) - SL + (y + SL + q * SR) = y := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg]; omega

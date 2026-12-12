-- Prove2me | solution 2 for RleRelaxationV3.qeq_25_102
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:04:48.002298+00:00
-- url     : https://prove2.me/submissions/b6bbf711-4905-4c08-8771-3e2e4866a839

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (p : Q) (h : 102 * p.num - 25 * (p.den : Int) = 0) :
    qEq p ⟨25, 102, by decide⟩ := by
  dsimp only [qEq]
  have h102 : ((102 : Nat) : Int) = 102 := rfl
  rw [h102]
  omega

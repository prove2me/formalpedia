-- Prove2me | solution 1 for P03_SharedCorrectionCancellation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:57:24.979501+00:00
-- url     : https://prove2.me/submissions/1d3d1221-5623-4283-9e6b-af02a8576ad1

import Definitions.hex_85.hex_86.Def_P03_SharedCorrectionModel

namespace P03GeneralCorrection

theorem correctionFormula (w : Bool) (l : List (Bool × Bool)) :
    corrected w l = Bool.xor (raw l) (support l && w) := by
  induction l with
  | nil => cases w <;> decide
  | cons head tail ih =>
    have hdef : corrected w (head::tail) =
        Bool.xor (Bool.xor head.1 (head.2 && w)) (corrected w tail) := rfl
    rw [hdef,ih]
    change Bool.xor (Bool.xor head.1 (head.2 && w)) (Bool.xor (raw tail) (support tail && w)) =
      Bool.xor (Bool.xor head.1 (raw tail)) (Bool.xor head.2 (support tail) && w)
    cases hf : head.1 <;> cases hs : head.2 <;> cases hraw : raw tail <;>
      cases hsup : support tail <;> cases w <;> decide
theorem reconstruct (w : Bool) (l : List (Bool × Bool)) :
    Bool.xor (corrected w l) (support l && w) = raw l := by
  rw [correctionFormula]
  cases hraw : raw l <;> cases hs : support l <;> cases w <;> decide
theorem diagonalZero (w p : Bool) (h : w = false → p = false) :
    Bool.xor p (p && w) = false := by
  cases w
  · rw [h rfl]; decide
  · cases p <;> decide

end P03GeneralCorrection

theorem solution : P03GeneralCorrection.Statement := by
  constructor
  · intro w l
    exact ⟨P03GeneralCorrection.correctionFormula w l, P03GeneralCorrection.reconstruct w l⟩
  · exact P03GeneralCorrection.diagonalZero

#print axioms solution

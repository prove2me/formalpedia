-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.pairTargetColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:55.488177+00:00
-- url     : https://prove2.me/submissions/26487bbb-7fbf-496b-beb0-c47ff89e4237

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_cb.hex_ff.Thm_ColomboGeneralK2_OddPlucker_pairRowFrameIndex_equiv

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairTargetColFrameIndex p ((pairSumEquiv n).symm i) =
      p.succAboveOrderEmb (qRow n i) := by
  have hpoint (u : Fin 2 ⊕ Fin n) :
      pairTargetColFrameIndex p u = p.succAbove (pairRowFrameIndex n u) := by
    rcases u with x | x
    · fin_cases x
      · change (0 : Fin (n + 3)) = p.succAbove 0
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · change (0 : Fin (n + 3)) < p
          exact hp0
      · change Fin.last (n + 2) = p.succAbove (Fin.last (n + 1))
        rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · change (p : Nat) ≤ n + 1
          omega
    · rfl
  rw [hpoint, pairRowFrameIndex_equiv]
  rfl
end ColomboGeneralK2.OddPlucker

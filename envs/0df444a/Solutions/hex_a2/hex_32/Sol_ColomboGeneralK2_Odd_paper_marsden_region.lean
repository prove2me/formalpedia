-- Prove2me | solution 1 for ColomboGeneralK2.Odd.paper_marsden_region
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:46.360409+00:00
-- url     : https://prove2.me/submissions/c44f5265-7a86-43c8-b7d5-e52cd3b042e9

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) {y : ℝ}
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    D.openKnot ⟨m - 2, by have hm' := D.hm; omega⟩ ≤ y ∧
      y < D.openKnot ⟨4 * m - 2 - (m - 2) - 1, by have hm' := D.hm; omega⟩ := by
  have _ := hm
  unfold TwoFanData.openKnot
  constructor
  · rw [dif_pos (by dsimp; omega)]
    exact le_of_lt hy.1
  · rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
    exact hy.2

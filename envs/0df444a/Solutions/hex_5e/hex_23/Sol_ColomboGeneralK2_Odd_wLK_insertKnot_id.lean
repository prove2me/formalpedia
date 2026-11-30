-- Prove2me | solution 1 for ColomboGeneralK2.Odd.wLK_insertKnot_id
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:19.99962+00:00
-- url     : https://prove2.me/submissions/f10fbad5-b1e4-4be9-8d5e-ba520ac0bdaf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {i k : Nat}
    (x : ℝ) (h : i + k + 1 < insertPos K τ) :
    wLK K i k x = wLK (insertKnot K τ) i k x := by
  have hp : insertPos K τ ≤ n := insertPos_le K τ
  have h1 : knotAt (insertKnot K τ) i = knotAt K i := by
    unfold knotAt insertKnot
    rw [dif_pos (by omega), dif_pos (by simpa using (by omega : i < insertPos K τ)),
      dif_pos (by omega)]
  have h2 : knotAt (insertKnot K τ) (i + k + 1) = knotAt K (i + k + 1) := by
    unfold knotAt insertKnot
    rw [dif_pos (by omega), dif_pos (by simpa using (by omega : i + k + 1 < insertPos K τ)),
      dif_pos (by omega)]
  unfold wLK
  rw [h1, h2]

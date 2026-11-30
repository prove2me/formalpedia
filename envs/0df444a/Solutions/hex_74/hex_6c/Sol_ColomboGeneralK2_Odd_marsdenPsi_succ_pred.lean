-- Prove2me | solution 1 for ColomboGeneralK2.Odd.marsdenPsi_succ_pred
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:32.893663+00:00
-- url     : https://prove2.me/submissions/c71a1a8b-ea56-4677-bfdb-627b6048f0ab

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

theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) {d i : Nat}
    (hi : 0 < i) (t : ℝ) :
    marsdenPsi K (d + 1) (i - 1) t = (t - knotAt K i) * marsdenPsi K d i t := by
  unfold marsdenPsi
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [show (i - 1) + ((0 : Fin (d + 1)) : Nat) + 1 = i by simp; omega]
  · refine Finset.prod_congr rfl fun h _ => ?_
    rw [show (i - 1) + (h.succ : Nat) + 1 = i + (h : Nat) + 1 by simp; omega]

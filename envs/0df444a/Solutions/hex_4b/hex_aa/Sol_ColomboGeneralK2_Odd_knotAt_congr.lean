-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_congr
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:11.990136+00:00
-- url     : https://prove2.me/submissions/8b497318-e382-46ce-b2d9-3179cf9ca0d8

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

theorem solution {n : Nat} [NeZero n] {K K' : Fin n → ℝ} (h : ∀ i : Fin n, K i = K' i) :
    knotAt K = knotAt K' := by
  funext j
  unfold knotAt
  split_ifs <;> exact h _

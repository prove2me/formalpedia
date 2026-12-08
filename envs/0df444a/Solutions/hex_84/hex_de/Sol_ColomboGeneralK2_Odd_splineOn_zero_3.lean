-- Prove2me | solution 3 for ColomboGeneralK2.Odd.splineOn_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:10:40.430187+00:00
-- url     : https://prove2.me/submissions/126a16a1-7f9d-47ca-bf41-d453ac3a0476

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
theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) (i : Nat) (y : ℝ) :
    splineOn K i 0 y = if knotAt K i ≤ y ∧ y < knotAt K (i + 1) then 1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold splineOn; try unfold knotAt; first | rfl | simp_all | ring | omega | grind | aesop)

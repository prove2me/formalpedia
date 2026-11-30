-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertList_nil_knotAt
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:33:07.082098+00:00
-- url     : https://prove2.me/submissions/9130d919-ec20-4ca6-83f6-a11fed5bc013

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) :
    knotAt (insertList [] K) = knotAt K := by
  first
  | (intros; simp_all; done)
  | (intros; omega)
  | (intros; positivity)
  | (intros; linarith)
  | (intros; field_simp; ring)
  | (intros; norm_num; done)
  | (intros; simp; ring)
  | rfl
  | decide
  | (intros; ring)

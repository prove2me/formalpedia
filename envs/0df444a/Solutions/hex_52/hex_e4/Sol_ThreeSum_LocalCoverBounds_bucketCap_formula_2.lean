-- Prove2me | solution 2 for ThreeSum.LocalCoverBounds.bucketCap_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:27.317999+00:00
-- url     : https://prove2.me/submissions/129290e8-a376-4d25-8ec2-49daaedfaa49

import Definitions.hex_51.hex_73.Def_Submission_ThreeSum_LayerCounts
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
set_option autoImplicit false
open ThreeSum ThreeSum.LocalCoverBounds
open scoped BigOperators
theorem solution (V p : ℕ) :
    bucketCap V p = (4 * (p + V) + p - 1) / p := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

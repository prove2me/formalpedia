-- Prove2me | solution 2 for SZ.digitSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:58.028558+00:00
-- url     : https://prove2.me/submissions/e6c703fb-bf35-40d3-a89f-323ed4977746

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
set_option autoImplicit false
open SZ
open Finset Filter Topology
variable {m : ℕ} {d : ℕ → ℤ}
theorem solution (m : ℕ) (d : ℕ → ℤ) : digitSum m d 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

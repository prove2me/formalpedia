-- Prove2me | solution 3 for Lean4LPD.partFactor_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:03.315709+00:00
-- url     : https://prove2.me/submissions/b6100e62-77fd-4ee1-9a69-584ac8111310

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_7c.hex_fe.Def_LeanPool_LowWeightPauliDynamics_Constants_PartFactor
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
theorem solution {j : ℕ} {s : ℝ} (hs : (j : ℝ) ≤ s) :
    0 < ∏ i ∈ range j, (s - j + 1 + i) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold range; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)

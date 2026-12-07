-- Prove2me | solution 2 for Lean4LPD.partFactor_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:16:01.459357+00:00
-- url     : https://prove2.me/submissions/eb7a4a27-c99c-4e37-b1b0-97c0a33bf307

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
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith

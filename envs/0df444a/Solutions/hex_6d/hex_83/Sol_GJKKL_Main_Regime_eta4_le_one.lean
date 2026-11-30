-- Prove2me | solution 1 for GJKKL.Main.Regime.eta4_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:16:28.847422+00:00
-- url     : https://prove2.me/submissions/107963e7-8627-4b3c-97c2-55d9208e6498

module
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
public import Definitions.hex_64.hex_18.Def_GJKKL_Trajectory_Functions
public import Definitions.hex_e4.hex_61.Def_GJKKL_Greedy_VertexCount
public import Definitions.hex_3c.hex_19.Def_GJKKL_Main_Parameters
public import Theorems.hex_ca.hex_28.Thm_GJKKL_Main_Regime_one_le_d

set_option autoImplicit true
@[expose] public section
public section
open GJKKL GJKKL.Main
open Finset Real Pseudorandom GJKKL.Trajectory
open GJKKL.Main.Regime
variable {k : ℕ} {ε d : ℝ} (R : Regime k ε d)
include R
namespace GJKKL.Main.Regime
theorem _root_.solution : d ^ (-(ε ^ 4)) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos R.one_le_d (by have := pow_pos R.ε_pos 4; linarith)
end GJKKL.Main.Regime

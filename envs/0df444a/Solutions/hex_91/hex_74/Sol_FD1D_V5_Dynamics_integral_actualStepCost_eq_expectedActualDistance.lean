-- Prove2me | solution 1 for FD1D.V5.Dynamics.integral_actualStepCost_eq_expectedActualDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:27.046345+00:00
-- url     : https://prove2.me/submissions/cbf66876-871c-425e-93af-55ebad98b723

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m) :
    ∫ u in Icc (0 : ℝ) 1, actualStepCost a C fallback u =
      C.expectedActualDistance (stateDyadicMass a C.countState) fallback := by
  rfl
end FD1D.V5.Dynamics

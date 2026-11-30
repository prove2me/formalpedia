-- Prove2me | solution 1 for FD1D.V5.Dynamics.integral_actualStepSquaredCost_eq_expected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:46.794988+00:00
-- url     : https://prove2.me/submissions/f5079c45-8e69-49bf-b16f-1ff7b0c376fa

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
    ∫ u in Icc (0 : ℝ) 1, actualStepSquaredCost a C fallback u =
      Transport.expectedActualSquaredDistance C
        (stateDyadicMass a C.countState) fallback := by
  rfl
end FD1D.V5.Dynamics

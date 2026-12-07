-- Prove2me | solution 2 for Formalism.L2.SG.Pf.CarrierBase.single_dot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:10:44.065543+00:00
-- url     : https://prove2.me/submissions/b210c838-895a-4554-ad78-5461f373dd04

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}
theorem solution (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    star (Pi.single p (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (A *ᵥ (Pi.single q (1 : ℂ) : Fin n → ℂ)) = A p q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

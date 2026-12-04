-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.trM_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:15:38.178413+00:00
-- url     : https://prove2.me/submissions/5e60d9ea-197c-418a-afce-32b2cf26b39c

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
namespace Formalism.L2.SG.Pf.CarrierBase
theorem _root_.solution (F G : PtRepPf.Fr ε r k) (y : Fin n → ℂ) :
    trM F G *ᵥ y = ∑ i, hJ ε (F.dv i) y • G.bv i := by
  rw [trM, LinearMap.toMatrix'_mulVec]
  rfl
end Formalism.L2.SG.Pf.CarrierBase

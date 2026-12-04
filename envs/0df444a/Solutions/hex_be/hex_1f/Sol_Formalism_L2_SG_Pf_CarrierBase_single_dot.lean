-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.single_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:15:34.736488+00:00
-- url     : https://prove2.me/submissions/393783f9-6e53-4150-981b-cc6c88b75864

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    star (Pi.single p (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (A *ᵥ (Pi.single q (1 : ℂ) : Fin n → ℂ)) = A p q := by
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  rfl
end Formalism.L2.SG.Pf.CarrierBase

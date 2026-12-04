-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.fix_zd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:04:24.224864+00:00
-- url     : https://prove2.me/submissions/0fef8b8a-3c24-4369-ad39-915c08c3a911

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hz : H *ᵥ F.z = F.z) : H *ᵥ F.zd = F.zd := by
  show H *ᵥ ((-(F.T : ℂ)⁻¹) • F.z) = (-(F.T : ℂ)⁻¹) • F.z
  rw [Matrix.mulVec_smul, hz]
end Formalism.L2.SG.Pf.Bridge

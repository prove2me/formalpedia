-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyIntTor.tor_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:03:19.533756+00:00
-- url     : https://prove2.me/submissions/375a1a30-ea82-4fe2-ba3b-4c30141542e8

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_52.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntTor
import Theorems.hex_11.hex_79.Thm_Formalism_L2_SG_Pf_Choice_torS_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntTor
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.EnergyIntTor
theorem _root_.solution {μ : ℂ} (hμ : μ ≠ 0) : torS μ k r ∈ UH (Hpk k r) := torS_gram μ hμ
end Formalism.L2.SG.RealObj.EnergyIntTor

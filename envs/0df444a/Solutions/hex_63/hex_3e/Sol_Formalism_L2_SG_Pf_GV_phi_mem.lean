-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:01.484968+00:00
-- url     : https://prove2.me/submissions/00e6165b-e3ed-436f-a8fc-707594b604a2

import Mathlib
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
import Theorems.hex_64.hex_ec.Thm_Formalism_L2_SG_Pf_GV_iota_mem
import Theorems.hex_17.hex_9d.Thm_Formalism_L2_SG_Pf_GV_uMat_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution (g : ↥(Formalism.REAL.UJ (εT k))) : Matrix.of (phi k r g) ∈ UWset k r (wLastV k r) := iota_mem (uMat_unitary g)
end Formalism.L2.SG.Pf.GV

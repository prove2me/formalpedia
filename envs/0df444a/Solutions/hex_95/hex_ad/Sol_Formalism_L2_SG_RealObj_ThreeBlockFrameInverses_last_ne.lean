-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.last_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:56:01.090456+00:00
-- url     : https://prove2.me/submissions/7d4c3f1a-6b34-4e9b-8a84-aed5a8bd5857

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {r : ℕ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution (b : Fin r) : Fin.last r ≠ Fin.castSucc b := (Fin.castSucc_lt_last b).ne'
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses

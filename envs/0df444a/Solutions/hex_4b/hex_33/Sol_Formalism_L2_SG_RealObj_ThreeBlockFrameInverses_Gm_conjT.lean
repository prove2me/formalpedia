-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Gm_conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:57.279524+00:00
-- url     : https://prove2.me/submissions/57347cb2-2c23-4435-9dda-9ebdf6b625a1

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Theorems.hex_ae.hex_44.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_conjT
import Theorems.hex_a6.hex_99.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_conjT
import Theorems.hex_3b.hex_3a.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_conjT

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
variable {n r : ℕ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution {t : ℂ} (hts : star t = t) : (Gm (r := r) t)ᴴ = Gm t := by
  unfold Gm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul, hts, Pl_conjT, EmT_conjT, Em_conjT,
    Matrix.conjTranspose_zero]
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses

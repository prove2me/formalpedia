-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Gm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:25:13.062363+00:00
-- url     : https://prove2.me/submissions/7fe735b4-90a4-4e4d-a389-52ea5fe8ca90

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Theorems.hex_e5.hex_3e.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_Em
import Theorems.hex_d2.hex_c3.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_mul_Pl
import Theorems.hex_1c.hex_b9.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_Pl
import Theorems.hex_e0.hex_ad.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_mul_Em
import Theorems.hex_a5.hex_05.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_mul_EmT
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
theorem _root_.solution (s u : ℂ) (h : s * u = 1) : Gm (r := r) s * Gm u = 1 := by
  unfold Gm
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, Pl_mul_Pl, smul_smul, h, one_smul, Em_mul_EmT]
    abel
  · rw [Matrix.smul_mul, Pl_mul_Em, smul_zero, Matrix.mul_zero, add_zero]
  · rw [Matrix.mul_smul, EmT_mul_Pl, smul_zero, Matrix.zero_mul, add_zero]
  · rw [EmT_mul_Em, Matrix.zero_mul, add_zero]
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses

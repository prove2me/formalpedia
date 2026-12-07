-- Prove2me | solution 2 for GlobalTheory.Unfold.CntC.gmap_inv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:29:22.09842+00:00
-- url     : https://prove2.me/submissions/b092b912-77eb-458d-bcb1-6963a62c0cbb

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryMapFlagSpacesStatement
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentFrameAdaptedAndInvMemStatement
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesEqOfAdaptedIsometryInnerLatticesEqStatement
import Definitions.hex_26.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerLatticeIdentificationCompatOfGraphEqStatement
import Definitions.hex_37.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRightChangeMovesFlagComplementStatement
import Definitions.hex_13.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRationalInnerClassAreTranslates
import Theorems.hex_67.hex_57.Thm_GlobalTheory_Unfold_CntC_gmap_mul
import Theorems.hex_3c.hex_15.Thm_GlobalTheory_Unfold_CntC_gmap_one
import Theorems.hex_23.hex_b5.Thm_GlobalTheory_Unfold_SideEq_gmap_mul
import Theorems.hex_9f.hex_3d.Thm_GlobalTheory_Unfold_SideEq_gmap_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.CntC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Unfold.CntC
theorem _root_.solution {a : GV D} {M N : LV D} (h : Formalism.HermitianLatticesTheory.gmap a M = N) : Formalism.HermitianLatticesTheory.gmap a⁻¹ N = M := by
  rw [← h, ← gmap_mul, inv_mul_cancel, gmap_one]
end GlobalTheory.Unfold.CntC

-- Prove2me | solution 1 for GlobalTheory.Unfold.CntC.adapt_mapLF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:06:20.256016+00:00
-- url     : https://prove2.me/submissions/6cac3f33-0af0-4d0f-8923-171b8209aaa6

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
import Theorems.hex_23.hex_28.Thm_GlobalTheory_Unfold_CntC_frame_mapLF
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
theorem solution {T : D.host.E} {F G : LFlag (VS D) D.R.rS T} {γ g : GV D}
    (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) : Adapt g (mapLF γ F) G ↔ Adapt (g * γ) F G := by
  simp only [Adapt, frame_mapLF F hγ, LinearEquiv.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_mem h1 hγ, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := mul_mem h1 (inv_mem hγ)
    rwa [mul_inv_cancel_right] at this

-- Prove2me | solution 1 for GlobalTheory.Amp.AbsSide.continuousOn_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:45.698964+00:00
-- url     : https://prove2.me/submissions/068996c0-ebbe-48e3-8aa5-bd9a43adae91

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TailMassLeOfMajorantLengthMomentBoundStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfoldingStatement
import Definitions.hex_84.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeTwoFlagsGeneralPositionStatement
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationAbsoluteSidePieceBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.AbsSide
variable {k r : ℕ}
namespace GlobalTheory.Amp.AbsSide
theorem _root_.solution {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {g : X → E} {s : Set X}
    (hg : ContinuousOn g s) : ContinuousOn (fun x => (‖g x‖₊ : ℝ≥0∞) ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn (ENNReal.continuous_coe.comp_continuousOn hg.nnnorm)
end GlobalTheory.Amp.AbsSide

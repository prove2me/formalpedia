-- Prove2me | solution 1 for GlobalTheory.AscFin.exists_std_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:14.928162+00:00
-- url     : https://prove2.me/submissions/7e828708-76a7-4295-866a-8d59c1c423a8

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExtendByZeroTrivialDecomposition
import Definitions.hex_4c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStandardAuxiliaryFramesAllRowGrids
import Theorems.hex_d9.hex_13.Thm_GlobalTheory_AscFin_auxiliaryFrames_standard
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
namespace GlobalTheory.AscFin
theorem _root_.solution : All fun {_} _ _ _ {G} _ _ => ∃ F : Frames G, Std F :=
  fun _ _ _ _ _ _ _ G _ _ _ => ⟨_, auxiliaryFrames_standard G⟩
end GlobalTheory.AscFin

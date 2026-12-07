-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.builtG_errOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:21.875906+00:00
-- url     : https://prove2.me/submissions/e509dc5c-1e90-4a4c-9462-e69bcd4a74aa

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_9b.hex_0d.Thm_GlobalTheory_Core_AtG_builtG_intro
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_Mem_Col2_TrueColsTest_law0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG GlobalTheory.Core.AtG.BuiltModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
namespace GlobalTheory.Core.AtG.BuiltModel
theorem _root_.solution (I : TC B X) (h : I.Ok) (hJ : I.JetsIn) (l : I.Laws) (Z : TC.Later B (I.cols l)) :
    BuiltG (I.rec7 l Z) (errOf I l Z) :=
  builtG_intro I l Z h hJ (TrueColsTest.law0 h l) _ rfl
end GlobalTheory.Core.AtG.BuiltModel

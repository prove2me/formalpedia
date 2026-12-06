-- Prove2me | solution 2 for GlobalTheory.T.torus_exponent_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:24:40.844531+00:00
-- url     : https://prove2.me/submissions/28221ccd-e6b1-4f32-af70-8aadc984e5df

import Mathlib
import Definitions.hex_1c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusExponentTail
import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_46.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusExponentTailStatement
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_CompanionTheory_TorusExpU_torusExp
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PExp
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.F.Tail.PExp
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.TorusExp := by
  first | exact @GlobalTheory.CompanionTheory.TorusExpU.torusExp | exact GlobalTheory.CompanionTheory.TorusExpU.torusExp | (intros; apply GlobalTheory.CompanionTheory.TorusExpU.torusExp <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.F.Tail.PExp

-- Prove2me | solution 1 for GlobalTheory.SignedParTest.hasParam_sing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:59.443948+00:00
-- url     : https://prove2.me/submissions/bacf0a78-a0a6-4896-811a-d78fa053199b

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Theorems.hex_98.hex_de.Thm_GlobalTheory_SignedParTest_blattner_sing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory GlobalTheory.SignedParTest
namespace GlobalTheory.SignedParTest
theorem _root_.solution {T : GrpData 2 0} (R : DSRep T) : HasParam R (fun _ => 0) ↔ HasParam R rhoTwo := by
  unfold HasParam; rw [blattner_sing]
end GlobalTheory.SignedParTest

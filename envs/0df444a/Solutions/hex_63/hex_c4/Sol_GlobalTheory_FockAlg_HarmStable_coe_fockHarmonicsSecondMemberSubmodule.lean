-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmStable.coe_fockHarmonicsSecondMemberSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:48.457089+00:00
-- url     : https://prove2.me/submissions/b22d1298-b54a-472a-b2f7-4bedd4376fc3

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Theorems.hex_1d.hex_9b.Thm_GlobalTheory_FockAlg_HarmStable_coe_lowKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable
variable {p q r s : ℕ}
namespace GlobalTheory.FockAlg.HarmStable
theorem _root_.solution : (sub2 p q r s : Set (Pol p q r s)) = harm2 p q r s := coe_lowKer _ _
end GlobalTheory.FockAlg.HarmStable

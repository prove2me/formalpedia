-- Prove2me | solution 1 for GlobalTheory.CxCoh.joinedOne_inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:41.708032+00:00
-- url     : https://prove2.me/submissions/64572fe7-7731-4963-aa01-7c51b73813f5

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyZeroOneInstances

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.CxCoh
namespace GlobalTheory.CxCoh
theorem _root_.solution : JoinedOne.{1, 1} ∧ JoinedOne.{1, 0} ∧ JoinedOne.{0, 0} :=
  ⟨joinedOne_cohomology, joinedOne_cohomology, joinedOne_cohomology⟩
end GlobalTheory.CxCoh

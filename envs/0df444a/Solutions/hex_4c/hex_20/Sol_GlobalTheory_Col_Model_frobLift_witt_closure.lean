-- Prove2me | solution 1 for GlobalTheory.Col.Model.frobLift_witt_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:04.505865+00:00
-- url     : https://prove2.me/submissions/1d26700f-a1a5-4147-8bd9-c60a0455f7dc

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
import Theorems.hex_53.hex_5e.Thm_GlobalTheory_Col_Model_frobLift_witt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
namespace GlobalTheory.Col.Model
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] :
    FrobLift (WittVector p (AlgebraicClosure (ZMod p))) p (WittVector.frobeniusEquiv p (AlgebraicClosure (ZMod p))) :=
  frobLift_witt p _
end GlobalTheory.Col.Model

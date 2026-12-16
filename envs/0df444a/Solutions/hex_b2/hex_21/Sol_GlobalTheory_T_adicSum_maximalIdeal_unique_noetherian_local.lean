-- Prove2me | solution 1 for GlobalTheory.T.adicSum_maximalIdeal_unique_noetherian_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:20.135323+00:00
-- url     : https://prove2.me/submissions/00b28b57-10b3-4431-a1c0-ce4aa14db0d5

import Mathlib
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocal
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocalStatement
import Theorems.hex_31.hex_8a.Thm_GlobalTheory_Poinc_sumI_maximalIdeal_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.UT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (Ix : Type) (x : Ix → R) (s s' : R), SumI (maximalIdeal R) x s → SumI (maximalIdeal R) x s' → s = s' := by
  first | exact @GlobalTheory.Poinc.sumI_maximalIdeal_unique | exact GlobalTheory.Poinc.sumI_maximalIdeal_unique | (intros; apply GlobalTheory.Poinc.sumI_maximalIdeal_unique <;> assumption)
end _root_.GlobalTheory.T

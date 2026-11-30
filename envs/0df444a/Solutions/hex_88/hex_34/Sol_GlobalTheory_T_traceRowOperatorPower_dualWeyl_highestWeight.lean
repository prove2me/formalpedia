-- Prove2me | solution 1 for GlobalTheory.T.traceRowOperatorPower_dualWeyl_highestWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:07:08.189684+00:00
-- url     : https://prove2.me/submissions/74657785-1dc6-43cb-ae2c-f6483c298f61

import Mathlib
import Definitions.hex_f9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylHighestWeight
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_50.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylHighestWeightStatement
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_Alc_gel_dualWeyl_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (ν : Fin N → ℕ), Antitone ν → ∀ k : ℕ, ∀ f ∈ dualWeyl ℚ N N ν, gel ℚ N N k f = hcVal ℚ (fun i => (ν i : ℚ)) k • f := by
  first | exact @GlobalTheory.Alc.gel_dualWeyl_rat | exact GlobalTheory.Alc.gel_dualWeyl_rat | (intros; apply GlobalTheory.Alc.gel_dualWeyl_rat <;> assumption)
end _root_.GlobalTheory.T

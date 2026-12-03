-- Prove2me | solution 1 for GlobalTheory.T.teichmullerTiltMinusOne_dvd_of_theta_frobenius_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:53:03.013084+00:00
-- url     : https://prove2.me/submissions/ae5ab7ad-9f18-4d54-81a1-5ac5de0d6334

import Mathlib
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZeroStatement
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_MemLoc_mu_dvd_of_theta_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ e : Per.Fl l, IsEps e → ∀ a : Per.Ainf l, (∀ n : ℕ, Per.θ l ((Per.φA l)^[n] a) = 0) → mu e ∣ a := by
  first | exact @GlobalTheory.MemLoc.mu_dvd_of_theta_frob | exact GlobalTheory.MemLoc.mu_dvd_of_theta_frob | (intros; apply GlobalTheory.MemLoc.mu_dvd_of_theta_frob <;> assumption)
end _root_.GlobalTheory.T

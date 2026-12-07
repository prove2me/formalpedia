-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.r0_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.904114+00:00
-- url     : https://prove2.me/submissions/37a8e758-7fb0-4c2c-95db-dab321415c7f

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution : 0 < r0 := by unfold r0; positivity
end GlobalTheory.CompanionTheory.HalfInt

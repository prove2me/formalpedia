-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EllipticTwist.theta_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:24:41.638899+00:00
-- url     : https://prove2.me/submissions/3f8e1b29-a547-461f-8c01-3f98173d108e

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_cb.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigenbasis
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_CompanionTheory_EllipticTwist_theta_val
import Theorems.hex_f4.hex_9e.Thm_GlobalTheory_CompanionTheory_EllipticTwist_theta_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllipticTwist
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.EllipticTwist
theorem _root_.solution (g : GL (Fin n) ℂ) :
    thetaR (starRingEnd ℂ) n (thetaR (starRingEnd ℂ) n g) = g :=
  Units.ext (by rw [theta_val, theta_inv_val, conjTranspose_conjTranspose])
end GlobalTheory.CompanionTheory.EllipticTwist

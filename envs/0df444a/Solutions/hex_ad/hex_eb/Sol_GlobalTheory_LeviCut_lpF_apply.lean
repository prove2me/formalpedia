-- Prove2me | solution 1 for GlobalTheory.LeviCut.lpF_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:59.593246+00:00
-- url     : https://prove2.me/submissions/5d9c467d-292d-4b61-b185-68dabbc30676

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
namespace GlobalTheory.LeviCut
theorem _root_.solution (N : ℕ) (ν : Fin N → ℕ) (x y : dualWeyl ℚ N N ν) :
    lpF N ν x y = fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) y := rfl
end GlobalTheory.LeviCut

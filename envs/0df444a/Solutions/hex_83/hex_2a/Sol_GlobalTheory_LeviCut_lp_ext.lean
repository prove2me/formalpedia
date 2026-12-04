-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:07.210884+00:00
-- url     : https://prove2.me/submissions/1c075046-c881-4161-9d7e-e8b5073fd411

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_ad.hex_eb.Thm_GlobalTheory_LeviCut_lpF_apply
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
theorem _root_.solution {N : ℕ} {ν : Fin N → ℕ} {a b : dualWeyl ℚ N N ν}
    (h : ∀ x : dualWeyl ℚ N N ν, fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) a = fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) b) :
    a = b := by
  rw [← sub_eq_zero]
  refine lpF_eq_zero _ fun x => ?_
  rw [← lpF_apply, map_sub, lpF_apply, lpF_apply, h, sub_self]
end GlobalTheory.LeviCut

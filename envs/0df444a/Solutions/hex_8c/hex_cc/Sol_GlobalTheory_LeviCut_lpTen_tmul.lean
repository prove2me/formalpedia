-- Prove2me | solution 1 for GlobalTheory.LeviCut.lpTen_tmul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:16.840056+00:00
-- url     : https://prove2.me/submissions/3c32a66d-fa20-4d1c-9802-870eeab8a3cd

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_68.hex_99.Thm_GlobalTheory_LeviCut_lpFock_apply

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
theorem solution (p q : ℕ) (a a' : MvPolynomial (Fin p × Fin p) ℚ) (b b' : MvPolynomial (Fin q × Fin q) ℚ) :
    lpTen p q (a ⊗ₜ b) (a' ⊗ₜ b') = fockQ a a' * fockQ b b' := by
  simp [lpTen, lpFock_apply, mul_comm]

-- Prove2me | solution 2 for GlobalTheory.WeylDuality.fockB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:37.464787+00:00
-- url     : https://prove2.me/submissions/194ae1bb-454e-44ca-819c-666405166e6a

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.WeylDuality
theorem solution {σ : Type} (f g : MvPolynomial σ ℚ) : fockB σ f g = fockQ f g := by 
  rfl

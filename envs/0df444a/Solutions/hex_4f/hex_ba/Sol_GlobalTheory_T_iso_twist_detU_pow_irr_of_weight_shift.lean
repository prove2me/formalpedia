-- Prove2me | solution 1 for GlobalTheory.T.iso_twist_detU_pow_irr_of_weight_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:21:44.005486+00:00
-- url     : https://prove2.me/submissions/551cd85c-648e-410d-b2a3-04ba3df59523

import Mathlib
import Definitions.hex_9c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShift
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShiftStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_OneFunctional_iso_twist_det_irr_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (c : ℤ) (lam lam' : DomWeight n), (∀ i, lam'.w i = lam.w i + c) → Iso (twist (detU n ^ c) (irr n lam)) (irr n lam') := by
  first | exact @GlobalTheory.OneFunctional.iso_twist_det_irr_shift | exact GlobalTheory.OneFunctional.iso_twist_det_irr_shift | (intros; apply GlobalTheory.OneFunctional.iso_twist_det_irr_shift <;> assumption)
end _root_.GlobalTheory.T

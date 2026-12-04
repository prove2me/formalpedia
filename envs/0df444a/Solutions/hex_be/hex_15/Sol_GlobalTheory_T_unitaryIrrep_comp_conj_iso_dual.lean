-- Prove2me | solution 1 for GlobalTheory.T.unitaryIrrep_comp_conj_iso_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:51.997736+00:00
-- url     : https://prove2.me/submissions/088cedb5-8947-400f-8e4b-c41548ae03c0

import Mathlib
import Definitions.hex_f1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDual
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDualStatement
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_OneFunctional_iso_irr_comp_conjU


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
theorem _root_.solution : ∀ (n : ℕ), 0 < n → ∀ lam : DomWeight n, Iso ((irr n lam).comp (conjU n) : Representation ℂ (U n) (nablaSq ℂ n lam)) (irr n lam.dual) := by
  first | exact @GlobalTheory.OneFunctional.iso_irr_comp_conjU | exact GlobalTheory.OneFunctional.iso_irr_comp_conjU | (intros; apply GlobalTheory.OneFunctional.iso_irr_comp_conjU <;> assumption)
end _root_.GlobalTheory.T

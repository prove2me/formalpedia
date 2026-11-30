-- Prove2me | solution 1 for GlobalTheory.T.periodic_continuous_integrable_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:37:57.726848+00:00
-- url     : https://prove2.me/submissions/1a71737f-71d8-4153-a018-66188e3453fd

import Mathlib
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomain
import Mathlib
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Theorems.hex_ba.hex_95.Thm_GlobalTheory_integrableOn_fundamentalDomain_of_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (F : (Fin g → ℂ) → ℝ) (Fd : Set (Fin g → ℂ)), Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Continuous F → (∀ (l : Λ) z, F (z + l) = F z) → IsAddFundamentalDomain Λ Fd volume → IntegrableOn F Fd volume := by
  first | exact @GlobalTheory.integrableOn_fundamentalDomain_of_periodic | exact GlobalTheory.integrableOn_fundamentalDomain_of_periodic | (intros; apply GlobalTheory.integrableOn_fundamentalDomain_of_periodic <;> assumption)
end _root_.GlobalTheory.T

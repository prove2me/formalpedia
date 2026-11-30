-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.casimir_content_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:10.797054+00:00
-- url     : https://prove2.me/submissions/a110ab33-a519-4971-909e-ff1ef83a88e1

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : CasimirContent := by
  intro r κ ρ
  rw [← Finset.sum_sub_distrib]
  have : ∀ b : Fin r, (κ b + if b = ρ then 1 else 0) * ((κ b + if b = ρ then 1 else 0) + (r : ℤ) - 1 - 2 * (b.val : ℤ)) -
      κ b * (κ b + (r : ℤ) - 1 - 2 * (b.val : ℤ)) = if b = ρ then 2 * κ ρ + (r : ℤ) - 2 * (ρ.val : ℤ) else 0 := by
    intro b
    by_cases h : b = ρ
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_ite_eq' ]
  simp
  ring
end Formalism.CohomologicalDescent.Symmetrization

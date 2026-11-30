-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.shape_bounds_of_mem_shapes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:39.66885+00:00
-- url     : https://prove2.me/submissions/720706fe-f14a-4add-9fa2-2ec6f44bd22b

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {p w i q : ℕ} {lam2 tau : Fin q → ℕ} (h : tau ∈ LD.shapes p w i lam2) :
    (∀ a, lam2 a ≤ tau a ∧ tau a ≤ lam2 a + i) ∧ ∑ a, tau a = ∑ a, lam2 a + i := by
  unfold LD.shapes at h
  rw [Finset.mem_filter, Fintype.mem_piFinset] at h
  exact ⟨fun a => Finset.mem_Icc.1 (h.1 a), h.2.2.1⟩
end Formalism.CohomologicalDescent.Symmetrization

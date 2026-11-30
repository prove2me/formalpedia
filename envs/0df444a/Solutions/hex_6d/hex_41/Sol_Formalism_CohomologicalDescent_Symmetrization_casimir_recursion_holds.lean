-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.casimir_recursion_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:39.817257+00:00
-- url     : https://prove2.me/submissions/94a7ea2b-3ebb-4d84-bdb9-962d1f0c8deb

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
theorem _root_.solution : CasimirStep := by
  intro A R _ _ ε hcomm j
  have h1 : ∀ b b' : R, (∑ i ∈ Finset.range (j + 1), ε i b b') * (∑ i ∈ Finset.range (j + 1), ε i b' b) =
      (∑ i ∈ Finset.range j, ε i b b') * (∑ i ∈ Finset.range j, ε i b' b) +
        (∑ a ∈ Finset.range j, ε a b b' * ε j b' b) + (∑ a ∈ Finset.range j, ε a b' b * ε j b b') +
        ε j b b' * ε j b' b := by
    intro b b'
    have e1 : (∑ i ∈ Finset.range j, ε i b b') * ε j b' b = ∑ a ∈ Finset.range j, ε a b b' * ε j b' b :=
      Finset.sum_mul _ _ _
    have e2 : ε j b b' * ∑ i ∈ Finset.range j, ε i b' b = ∑ a ∈ Finset.range j, ε a b' b * ε j b b' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => (hcomm j i (Finset.mem_range.1 hi).ne' _ _ _ _).eq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, mul_add, mul_add, e1, e2]
    abel
  have h2 : ∀ F : R → R → ℕ → A, ∑ b, ∑ b', ∑ a ∈ Finset.range j, F b b' a =
      ∑ a ∈ Finset.range j, ∑ b, ∑ b', F b b' a := by
    intro F
    calc _ = ∑ b, ∑ a ∈ Finset.range j, ∑ b', F b b' a := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have h3 : ∑ b, ∑ b', ∑ a ∈ Finset.range j, ε a b' b * ε j b b' =
      ∑ a ∈ Finset.range j, ∑ b, ∑ b', ε a b b' * ε j b' b := by
    rw [Finset.sum_comm, h2]
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, h3, two_nsmul]
  abel
end Formalism.CohomologicalDescent.Symmetrization

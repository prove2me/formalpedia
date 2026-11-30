-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.exists_mvPolynomial_algHom_commuting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:37.755394+00:00
-- url     : https://prove2.me/submissions/d25111d1-a734-4963-a26c-c66ae8539a77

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
open scoped IsMulCommutative
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ} (c : Fin n → Module.End O M)
    (hc : ∀ a b, Commute (c a) (c b)) :
    ∃ φ : MvPolynomial (Fin n) O →ₐ[O] Module.End O M,
      (∀ a, φ (MvPolynomial.X a) = c a) ∧ ∀ p, φ p ∈ Algebra.adjoin O (Set.range c) := by
  have : IsMulCommutative (Algebra.adjoin O (Set.range c)) := Algebra.isMulCommutative_adjoin O (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact (hc a b).eq)
  let ψ := MvPolynomial.aeval (R := O) (S₁ := Algebra.adjoin O (Set.range c))
    fun a : Fin n => (⟨c a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin O (Set.range c))
  refine ⟨(Algebra.adjoin O (Set.range c)).val.comp ψ, ?_, ?_⟩
  · intro a; simp [ψ]
  · intro p; exact (ψ p).2
end Formalism.CohomologicalDescent.Symmetrization

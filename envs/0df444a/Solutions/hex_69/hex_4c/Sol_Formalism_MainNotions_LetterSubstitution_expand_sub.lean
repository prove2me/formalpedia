-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.expand_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:50.724741+00:00
-- url     : https://prove2.me/submissions/6acc8bde-5d98-4b14-8495-b3bdaf2493a1

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution (y : MvPolynomial τ Kf) (N : Finset (τ →₀ ℕ)) (hN : y.support ⊆ N) :
    y = ∑ nu' ∈ N, y.coeff nu' • monomial nu' (1 : Kf) := by
  simp_rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← Finset.sum_subset hN]
  · exact (MvPolynomial.support_sum_monomial_coeff y).symm
  · intro x _ hx
    rw [MvPolynomial.notMem_support_iff.1 hx, MvPolynomial.monomial_zero]
end Formalism.MainNotions.LetterSubstitution

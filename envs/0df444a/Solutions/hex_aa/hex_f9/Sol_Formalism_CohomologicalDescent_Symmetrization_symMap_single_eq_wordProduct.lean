-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_single_eq_wordProduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:14.839025+00:00
-- url     : https://prove2.me/submissions/4676d31e-49f8-4f91-8a6e-3f2101f92595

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (S : HidaSetting k V P R) (n : ℕ) (g : Fin n → R × P) (u : S.W) :
    S.mu n (Pi.single g u) = S.Fw g (u : V) := by
  unfold HidaSetting.mu
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [hb]
  · intro hg; simp at hg
end Formalism.CohomologicalDescent.Symmetrization

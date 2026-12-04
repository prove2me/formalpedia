-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.symMap_norm_toSym_eq_factorial_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:18:33.128438+00:00
-- url     : https://prove2.me/submissions/a208d463-980d-4912-93cc-61f9e06e749b

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm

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
theorem _root_.solution (h3 : MuEquivariant) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    S.mu n (NmS k (toSym k z)) = n.factorial • S.mu n z := by
  rw [norm_toSym_eq_sum_perm, map_sum, Finset.sum_congr rfl (fun σ _ => (h3 k V P R S n z).2.2 σ)]
  simp [Fintype.card_perm]
end Formalism.CohomologicalDescent.Symmetrization

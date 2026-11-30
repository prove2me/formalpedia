-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_eq_first_add_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:19.833486+00:00
-- url     : https://prove2.me/submissions/fa602131-ba79-4177-b1a9-8905fdd87328

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_fd.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_sum_pairs_split_first_index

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) :
    raisingRemainder S n v z = firstPositionRemainder S n v z + tailRemainder S n v z :=
  sum_pairs_split_first_index n (fun j => contr k j v (S.w • z - Om k S.EW j z))
    (fun j l => contr k j v (permY k (Equiv.swap j l) z) + contr k l v (permY k (Equiv.swap j l) z))
end Formalism.CohomologicalDescent.Symmetrization

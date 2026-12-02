-- Prove2me | solution 1 for Formalism.L2.G.Pend.ap_C_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:23.462168+00:00
-- url     : https://prove2.me/submissions/0d039e95-3485-4b05-9165-179ae8274578

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
namespace Formalism.L2.G.Pend
theorem _root_.solution (c : S) (P F : MvPolynomial σ S) : ap (C c * P) F = c * ap P F := by
  rw [ap_eq (C c * P) F P.support (fun n hn => by
    rw [mem_support_iff, coeff_C_mul] at hn
    exact mem_support_iff.2 (right_ne_zero_of_mul hn)), ap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_C_mul]
  ring
end Formalism.L2.G.Pend

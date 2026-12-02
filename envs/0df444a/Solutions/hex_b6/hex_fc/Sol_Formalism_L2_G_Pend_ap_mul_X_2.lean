-- Prove2me | solution 2 for Formalism.L2.G.Pend.ap_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:15.333495+00:00
-- url     : https://prove2.me/submissions/c7b5523e-530e-469b-af99-870d44a310fe

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_6e.hex_d0.Thm_Formalism_L2_G_Pend_facS_add_single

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
theorem _root_.solution (P F : MvPolynomial σ S) (y : σ) : ap (P * X y) F = ap P (pderiv y F) := by
  unfold ap
  rw [support_mul_X, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [addRightEmbedding_apply, coeff_mul_X, facS_add_single, coeff_pderiv]
  ring
end Formalism.L2.G.Pend

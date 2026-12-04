-- Prove2me | solution 2 for Formalism.L2.G.Pend.ap_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:56.286155+00:00
-- url     : https://prove2.me/submissions/823022bd-ff21-4de3-a623-39376e5905ab

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_24.hex_3b.Thm_Formalism_L2_G_Pend_ap_sum_left
import Theorems.hex_53.hex_d3.Thm_Formalism_L2_G_Pend_ap_C_mul_left
import Theorems.hex_98.hex_b4.Thm_Formalism_L2_G_Pend_ap_sum_right
import Theorems.hex_b6.hex_fc.Thm_Formalism_L2_G_Pend_ap_mul_X
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_G_Pend_ap_C
import Theorems.hex_7d.hex_ed.Thm_Formalism_L2_G_Pend_constantCoeff_aeval_linP
import Theorems.hex_69.hex_75.Thm_Formalism_L2_G_Pend_pderiv_aeval_linP
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable (L : σ → σ → S)
namespace Formalism.L2.G.Pend
theorem _root_.solution (P : MvPolynomial σ S) : ∀ F : MvPolynomial σ S, ap P (aeval (linP L) F) = ap (aeval (linT L) P) F := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro F
    rw [aeval_C, algebraMap_eq, ap_C, ap_C, ← constantCoeff_eq, constantCoeff_aeval_linP]
  | add p q hp hq =>
    intro F
    rw [map_add, ap_add_left, ap_add_left, hp, hq]
  | mul_X p y hp =>
    intro F
    rw [ap_mul_X, pderiv_aeval_linP, ap_sum_right, map_mul, aeval_X]
    have h1 : linT L y = ∑ x, C (L x y) * X x := rfl
    rw [h1, Finset.mul_sum, ap_sum_left]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hp, ← ap_mul_X, ← ap_C_mul_left]
    congr 1
    ring
end Formalism.L2.G.Pend

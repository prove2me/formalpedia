-- Prove2me | solution 2 for Formalism.L2.G.Pend.facS_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:37:49.807754+00:00
-- url     : https://prove2.me/submissions/69b42f0c-91ca-477b-9e2a-7dda2058421e

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_fb.hex_f3.Thm_Formalism_L2_G_Pend_facS_univ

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
theorem _root_.solution (n : σ →₀ ℕ) (y : σ) :
    facS S (n + Finsupp.single y 1) = facS S n * ((n y : S) + 1) := by
  rw [facS_univ, facS_univ, ← Finset.mul_prod_erase univ _ (mem_univ y),
    ← Finset.mul_prod_erase univ (fun x => ((n x).factorial : S)) (mem_univ y)]
  have h1 : ∏ x ∈ univ.erase y, ((((n + Finsupp.single y 1 : σ →₀ ℕ)) x).factorial : S) = ∏ x ∈ univ.erase y, ((n x).factorial : S) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have : x ≠ y := (Finset.mem_erase.1 hx).1
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg this.symm, add_zero]
  rw [h1, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring
end Formalism.L2.G.Pend

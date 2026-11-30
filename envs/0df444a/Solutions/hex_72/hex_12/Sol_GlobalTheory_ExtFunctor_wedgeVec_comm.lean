-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.wedgeVec_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:26.815867+00:00
-- url     : https://prove2.me/submissions/df643d19-22e0-42cf-9d82-9796fef854f7

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply
import Theorems.hex_1a.hex_36.Thm_GlobalTheory_ExtFunctor_wedge_wedge_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (v v' : Fin m → ℂ) (w : Ext m) :
    wedgeVec v (wedgeVec v' w) = - wedgeVec v' (wedgeVec v w) := by
  have e : ∀ a b : Fin m → ℂ, wedgeVec a (wedgeVec b w) =
      ∑ k, ∑ l, (a k * b l) • wedge k (wedge l w) := by
    intro a b
    rw [wedgeVec_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wedgeVec_apply, show wedge k (∑ l, b l • wedge l w) = wedgeLin k (∑ l, b l • wedge l w) from rfl,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_smul]; rfl
  rw [e, e, eq_neg_iff_add_eq_zero, Finset.sum_comm (f := fun k l => (v' k * v l) • wedge k (wedge l w)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [mul_comm (v' l), ← smul_add, wedge_wedge_add, smul_zero]
end GlobalTheory.ExtFunctor

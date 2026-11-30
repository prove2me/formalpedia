-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.sgn_insert_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:41.312622+00:00
-- url     : https://prove2.me/submissions/7a633dd1-3473-4ccf-a4f5-a1f55bcfbf0a

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_db.hex_09.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_lt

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
theorem _root_.solution {a i : Fin m} {T : Finset (Fin m)} (ha : a ∉ T) (h : a < i) :
    sgn i (insert a T) = - sgn i T := by
  have := sgn_erase_of_lt (S := insert a T) (Finset.mem_insert_self a T) h
  rw [Finset.erase_insert ha] at this
  rw [this, neg_neg]
end GlobalTheory.ExtFunctor

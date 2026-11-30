-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.genProd_insert_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:59.278142+00:00
-- url     : https://prove2.me/submissions/26f4f098-6e4c-498c-8523-59fef3aed030

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply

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
theorem _root_.solution (φ : Matrix (Fin m) (Fin m) ℂ) {a : Fin m} {T : Finset (Fin m)}
    (ha : ∀ x ∈ T, a < x) : genProd φ (insert a T) = wedgeVec (φ a) (genProd φ T) := by
  have haT : a ∉ T := fun h => lt_irrefl a (ha a h)
  unfold genProd
  rw [Finset.sort_insert (· ≤ ·) (fun x hx => (ha x hx).le) haT, List.foldr_cons, wedgeVec_apply]
end GlobalTheory.ExtFunctor

-- Prove2me | solution 1 for GlobalTheory.ExtOne.genProd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:18:22.139848+00:00
-- url     : https://prove2.me/submissions/d736e025-0005-4a0f-9aa1-06d35fdb810f

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
import Theorems.hex_51.hex_72.Thm_GlobalTheory_ExtOne_wedge_single_of_lt
import Theorems.hex_60.hex_ac.Thm_GlobalTheory_ExtOne_sum_one_smul_wedge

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
open GlobalTheory GlobalTheory.ExtOne
namespace GlobalTheory.ExtOne
theorem _root_.solution {m : ℕ} (S : Finset (Fin m)) :
    genProd (1 : Matrix (Fin m) (Fin m) ℂ) S = Pi.single S 1 := by
  induction S using Finset.induction_on_min with
  | empty => simp [genProd]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsort : (insert a s).sort (· ≤ ·) = a :: s.sort (· ≤ ·) :=
      Finset.sort_insert _ (fun b hb => (ha b hb).le) has
    have ih' : genProd (1 : Matrix (Fin m) (Fin m) ℂ) s = Pi.single s 1 := ih
    unfold genProd at ih' ⊢
    rw [hsort, List.foldr_cons, ih', sum_one_smul_wedge, wedge_single_of_lt a s ha]
end GlobalTheory.ExtOne

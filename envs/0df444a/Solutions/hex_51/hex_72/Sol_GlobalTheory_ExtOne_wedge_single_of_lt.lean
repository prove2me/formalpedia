-- Prove2me | solution 1 for GlobalTheory.ExtOne.wedge_single_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:53.774134+00:00
-- url     : https://prove2.me/submissions/2117c4ef-e254-4c97-a26e-d63616b20dd3

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne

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
theorem _root_.solution {m : ℕ} (i : Fin m) (T : Finset (Fin m)) (hT : ∀ t ∈ T, i < t) :
    wedge i (Pi.single T (1 : ℂ)) = Pi.single (insert i T) 1 := by
  have hiT : i ∉ T := fun h => lt_irrefl i (hT i h)
  funext S
  by_cases hS : S = insert i T
  · subst hS
    have hf : (insert i T).filter (· < i) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx)
      · exact lt_irrefl x
      · exact fun h => lt_asymm h (hT x hx)
    simp [wedge, sgn, hf, Finset.erase_insert hiT]
  · rw [Pi.single_apply, if_neg hS]
    by_cases hi : i ∈ S
    · have hne : S.erase i ≠ T := by
        intro h; apply hS; rw [← h, Finset.insert_erase hi]
      simp [wedge, hi, Pi.single_apply, hne]
    · simp [wedge, hi]
end GlobalTheory.ExtOne

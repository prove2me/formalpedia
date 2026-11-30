-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.single_mem_coordFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:56.715808+00:00
-- url     : https://prove2.me/submissions/387ad0fa-f0dd-4b28-af39-43508255e7b9

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Theorems.hex_57.hex_88.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_mem_freeLattice_bool

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
noncomputable section
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}
namespace GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
theorem _root_.solution (a : Bool → w.valuationSubring) (h : a true ≠ a false)
    (κ : Bool → Fin 2) (s : Bool) (i : Fin 2) (hi : i ≠ κ s) :
    (Pi.single s (Pi.single i ((a true : C) - a false)) : Bool → Fin 2 → C) ∈ coordFil a κ := by
  have hδ : (a true : C) - a false ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  have hδm : (a true : C) - a false ∈ w.valuationSubring := sub_mem (a true).2 (a false).2
  refine ⟨(mem_freeLattice_bool a h _).2 fun j => ?_, fun t => ?_⟩
  · have hsw : w ((a false : C) - a true) = w ((a true : C) - a false) := w.map_sub_swap _ _
    cases s <;> by_cases e : j = i <;> simp [e, hδ, hδm, neg_div, hsw]
  · by_cases e : t = s
    · subst e; simp [hi.symm]
    · simp [e]
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

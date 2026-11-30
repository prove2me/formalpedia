-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.finrank_filSpace_coordFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:55.600384+00:00
-- url     : https://prove2.me/submissions/8179687e-f5b7-4be3-9d47-9a1f5e3d3063

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Theorems.hex_a3.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_single_mem_coordFil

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
    (κ κ' : Bool → Fin 2) (hκ : ∀ s, κ s ≠ κ' s) (s : Bool) :
    Module.finrank C (filSpace (coordFil a κ) s) = 1 := by
  have hδ : (a true : C) - a false ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  have hne : (Pi.single (κ' s) ((a true : C) - a false) : Fin 2 → C) ≠ 0 := by
    intro e
    have := congrFun e (κ' s)
    simp [hδ] at this
  have : filSpace (coordFil a κ) s =
      Submodule.span C {(Pi.single (κ' s) ((a true : C) - a false) : Fin 2 → C)} := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, ⟨-, h0⟩, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨x s (κ' s) / ((a true : C) - a false), ?_⟩
      funext i
      by_cases e : i = κ' s
      · simp [e, hδ]
      · have : i = κ s := by
          have := hκ s
          omega
        rw [this]
        simp [hκ s, h0 s]
    · refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨_, single_mem_coordFil a h κ s (κ' s) (hκ s).symm, by simp⟩
  rw [this, finrank_span_singleton hne]
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

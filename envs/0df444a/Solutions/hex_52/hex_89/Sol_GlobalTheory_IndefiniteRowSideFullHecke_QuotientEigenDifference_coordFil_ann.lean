-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.coordFil_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:39.77981+00:00
-- url     : https://prove2.me/submissions/bb94dd1e-5a5e-4807-af8b-a148d65fb5a6

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_apply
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
    (κ κ' : Bool → Fin 2) (hκ : ∀ s, κ s ≠ κ' s) (x : Bool → Fin 2 → C)
    (hx : x ∈ freeLattice a 2) :
    x ∈ coordFil a κ ↔ ∀ y ∈ coordFil a κ', resPair a 2 x y = 0 := by
  have hδ : (a true : C) - a false ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  constructor
  · rintro ⟨-, h0⟩ y ⟨-, h1⟩
    have key : ∀ s i, x s i * y s i = 0 := by
      intro s i
      by_cases e : i = κ s
      · rw [e, h0, zero_mul]
      · have : i = κ' s := by
          have := hκ s
          omega
        rw [this, h1, mul_zero]
    rw [resPair_apply]
    simp [key]
  · intro H
    refine ⟨hx, fun s => ?_⟩
    have := H _ (single_mem_coordFil a h κ' s (κ s) (hκ s))
    rw [resPair_apply, Finset.sum_eq_single (κ s)
      (fun j _ e => by cases s <;> simp [e]) (by simp)] at this
    cases s <;> simpa [hδ] using this
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

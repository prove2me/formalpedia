-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.mem_freeLattice_bool
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:22:48.169495+00:00
-- url     : https://prove2.me/submissions/7b82b3c3-5bbe-45a2-98a1-53a3f7516392

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference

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
theorem _root_.solution (a : Bool → w.valuationSubring) (h : a true ≠ a false) {r : ℕ}
    (x : Bool → Fin r → C) :
    x ∈ freeLattice a r ↔ ∀ i, x false i ∈ w.valuationSubring ∧
      (x true i - x false i) / ((a true : C) - a false) ∈ w.valuationSubring := by
  have hδ : (a true : C) - a false ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  constructor
  · intro hx i
    obtain ⟨f, hf⟩ := hx i
    obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub (a true) (a false) f
    refine ⟨by rw [hf]; exact Subtype.prop _, ?_⟩
    have := congrArg (fun z : w.valuationSubring => (z : C)) ht
    push_cast at this
    rw [hf, hf, this, mul_div_cancel_left₀ _ hδ]
    exact t.2
  · intro hx i
    obtain ⟨h0, h1⟩ := hx i
    refine ⟨Polynomial.C ⟨_, h0⟩ + Polynomial.C ⟨_, h1⟩ * (Polynomial.X - Polynomial.C (a false)),
      fun s => ?_⟩
    cases s
    · simp
    · simp [div_mul_cancel₀ _ hδ]
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

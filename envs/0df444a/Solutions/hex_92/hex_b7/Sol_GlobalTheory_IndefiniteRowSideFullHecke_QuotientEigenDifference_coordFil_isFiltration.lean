-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.coordFil_isFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:42.00003+00:00
-- url     : https://prove2.me/submissions/4152cff1-4854-45b7-8c2d-0b247d5baa19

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
theorem _root_.solution (a : Bool → w.valuationSubring) (κ : Bool → Fin 2) :
    IsFiltration a (coordFil a κ) where
  le := fun _ hx => hx.1
  stable := by
    rintro x ⟨hx, h0⟩
    refine ⟨fun i => ?_, fun s => by simp [unif, h0 s]⟩
    obtain ⟨f, hf⟩ := hx i
    exact ⟨Polynomial.X * f, fun s => by simp [unif, hf s, mul_comm]⟩
  saturated := by
    rintro x hx c hc ⟨-, h0⟩
    refine ⟨hx, fun s => ?_⟩
    have := h0 s
    have hc' : (c : C) ≠ 0 := fun e => hc (Subtype.ext e)
    simpa [Algebra.smul_def, hc, hc'] using this
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

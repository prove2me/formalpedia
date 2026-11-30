-- Prove2me | solution 1 for GlobalTheory.SquareIso.iso_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:45:58.565968+00:00
-- url     : https://prove2.me/submissions/1621e307-50b5-4812-a949-aebcf0c7c66b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
  {j₁ j₂ j₃ j₁' j₂' : Fl g → Pt E g → ℂ} {φ ψ : Pt E g → ℂ}
namespace GlobalTheory.SquareIso
theorem _root_.solution {c : E → ℂ} (hc : DifferentiableOn ℂ c B) (hc0 : ∀ b ∈ B, c b ≠ 0)
    (h : IsBundleIso B τ M j₁ j₂ φ) : IsBundleIso B τ M j₁ j₂ (fun P => φ P * c P.1) := by
  refine ⟨h.1.mul (hc.comp differentiableOn_fst fun P hP => hP.1),
    fun P hP => mul_ne_zero (h.2.1 P hP) (hc0 _ hP.1), fun l hl P hP => ?_⟩
  have e := h.2.2 l hl P hP
  show φ (transl τ l P) * c (transl τ l P).1 * j₁ l P = j₂ l P * (φ P * c P.1)
  have : (transl τ l P).1 = P.1 := rfl
  rw [this]
  linear_combination c P.1 * e
end GlobalTheory.SquareIso

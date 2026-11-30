-- Prove2me | solution 1 for GlobalTheory.HodgeHoriz.diagVal_horizForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:05:46.234334+00:00
-- url     : https://prove2.me/submissions/bc823de7-7203-4754-9f03-f309b168f92d

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz
namespace GlobalTheory.HodgeHoriz
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}
    [Fintype ι] {n : ℕ} (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (e : E → Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) (y ξ : E) (x : Fin n → ℝ)
    (hx : ∀ i, curvDiag H π e i y ξ ξ = x i) :
    diagVal (horizForm H π e lam y) ξ = -((2 * Real.pi)⁻¹ * ∑ i, lam i * x i) := by
  have : -I * horizForm H π e lam y ξ ξ =
      ((-((2 * Real.pi)⁻¹ * ∑ i, lam i * x i) : ℝ) : ℂ) := by
    simp only [horizForm, hx, kappa]
    push_cast
    linear_combination ((2 * (Real.pi : ℂ))⁻¹ * ∑ i, (lam i : ℂ) * x i) * I_mul_I
  rw [diagVal, this, ofReal_re]
end GlobalTheory.HodgeHoriz

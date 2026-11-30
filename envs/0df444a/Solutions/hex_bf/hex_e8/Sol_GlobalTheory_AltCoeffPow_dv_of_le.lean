-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.dv_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:40.85283+00:00
-- url     : https://prove2.me/submissions/2c39db55-3ec6-4ed2-9ddc-623e9585d03b

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {k e : ℕ} (h : k ≤ e) (v : ℝ) :
    dv k e v = ((e - k).factorial : ℝ)⁻¹ * v ^ (e - k) := by
  unfold dv
  congr 1
  have h1 := Nat.factorial_mul_descFactorial h
  have h2 : (e.factorial : ℝ) = ((e - k).factorial : ℝ) * (e.descFactorial k : ℝ) := by
    exact_mod_cast h1.symm
  have h3 : ((e - k).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (e.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [h2]; ring
end GlobalTheory.AltCoeffPow

-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:49:30.515083+00:00
-- url     : https://prove2.me/submissions/5306f40f-93cb-403f-8dc3-03d9e1dd5e54

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_32.hex_64.Thm_GlobalTheory_CurvRemainder_form_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution (P₀ P : Matrix n n ℂ) (σ : ℝ) (x y : n → ℂ) :
    (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) x y).re
      = (1 - σ) * (form P₀ x y).re + σ * (form P x y).re := by
  rw [form_comb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
end GlobalTheory.CurvRemainder

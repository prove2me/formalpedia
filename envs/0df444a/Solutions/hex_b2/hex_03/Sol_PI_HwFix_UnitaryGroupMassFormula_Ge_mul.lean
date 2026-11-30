-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.Ge_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:03:04.045312+00:00
-- url     : https://prove2.me/submissions/b215a235-f0c9-46c1-af7c-fa717746b6b7

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_48.hex_14.Thm_PI_HwFix_UnitaryGroupMassFormula_mem_Ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {w : σ → ℕ} {a b : ℕ} {F G : MvPolynomial σ K} (hF : F ∈ Ge w a) (hG : G ∈ Ge w b) :
    F * G ∈ Ge w (a + b) := by
  classical
  rw [mem_Ge] at hF hG ⊢
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h : Finsupp.weight w p.1 + Finsupp.weight w p.2 = Finsupp.weight w m := by rw [← map_add, hp]
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]
end PI.HwFix.UnitaryGroupMassFormula

-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.indicator_ball_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:36.106606+00:00
-- url     : https://prove2.me/submissions/27dc5c3a-6f73-475e-a8a6-8e6862cb61a1

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_09.hex_51.Thm_GlobalTheory_PrinTwo_Dilation_val_unit_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution (a : kˣ) (c : k) (r : kˣ) (x : k) :
    (ball c r).indicator (1 : k → ℂ) ((a : k) * x) =
      (ball (((a⁻¹ : kˣ) : k) * c) (a⁻¹ * r)).indicator 1 x := by
  have e : (a : k) * x - c = (a : k) * (x - ((a⁻¹ : kˣ) : k) * c) := by
    rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul]
  have hmem : (a : k) * x ∈ ball c r ↔ x ∈ ball (((a⁻¹ : kˣ) : k) * c) (a⁻¹ * r) := by
    show valuation k ((a : k) * x - c) ≤ valuation k (r : k) ↔
      valuation k (x - ((a⁻¹ : kˣ) : k) * c) ≤ valuation k (((a⁻¹ * r : kˣ)) : k)
    rw [e, map_mul, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
      le_inv_mul_iff₀ (zero_lt_iff.2 (val_unit_ne_zero a))]
  by_cases h : x ∈ ball (((a⁻¹ : kˣ) : k) * c) (a⁻¹ * r)
  · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]
end GlobalTheory.PrinTwo.Dilation

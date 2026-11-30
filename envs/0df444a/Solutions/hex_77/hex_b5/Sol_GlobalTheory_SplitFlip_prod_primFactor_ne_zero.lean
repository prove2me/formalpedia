-- Prove2me | solution 1 for GlobalTheory.SplitFlip.prod_primFactor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:39:39.618736+00:00
-- url     : https://prove2.me/submissions/31e0d507-306c-40fc-8cc9-aec5f2b86e2c

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
theorem _root_.solution {c : ℂ} (hc : ‖c‖ = 1) {a' d : ℕ} (h : (a' : ℝ) - 1 < (d : ℝ) / 2) :
    ∏ i ∈ Finset.range a', (1 - (resCard k : ℂ) ^ i * (c * (resCard k : ℂ) ^ (-(d : ℂ) / 2))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_
  have hq : 1 < resCard k := Finite.one_lt_card
  have hq' : (1 : ℝ) < resCard k := by exact_mod_cast hq
  have h1 := congrArg norm (sub_eq_zero.1 h0)
  rw [norm_mul, norm_mul, hc, one_mul, norm_one, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos (by omega), ← Real.rpow_natCast, ← Real.rpow_add (by linarith)] at h1
  refine (Real.rpow_lt_one_of_one_lt_of_neg hq' ?_).ne' h1
  have h2 : (i : ℝ) + 1 ≤ a' := by exact_mod_cast Finset.mem_range.1 hi
  have h3 : (-(d : ℂ) / 2).re = -(d : ℝ) / 2 := by simp
  rw [h3]; linarith
end GlobalTheory.SplitFlip

-- Prove2me | solution 1 for GlobalTheory.mixedSpace_traceForm_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:59.851643+00:00
-- url     : https://prove2.me/submissions/a922fef1-5876-45d5-9188-056e5c539ceb

import Mathlib
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceTraceFormNondegenerate
import Theorems.hex_94.hex_80.Thm_GlobalTheory_mixedSpace_trace_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Classical
namespace GlobalTheory
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F),
    (∀ η : mixedEmbedding.mixedSpace F,
      Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (ξ * η) = 0) → ξ = 0 := by
  intro F _ _ ξ h
  have h0 := h (ξ.1, fun w => (starRingEnd ℂ) (ξ.2 w))
  rw [mixedSpace_trace_eq] at h0
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Complex.mul_conj, Complex.ofReal_re] at h0
  have h1 : 0 ≤ ∑ w, ξ.1 w * ξ.1 w := Finset.sum_nonneg fun w _ => mul_self_nonneg _
  have h2 : 0 ≤ ∑ w, 2 * Complex.normSq (ξ.2 w) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have h3 : ∑ w, ξ.1 w * ξ.1 w = 0 := by linarith
  have h4 : ∑ w, 2 * Complex.normSq (ξ.2 w) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_self_nonneg _] at h3
  rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)] at h4
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.1 (h3 w (Finset.mem_univ _))
  · have := h4 w (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 (by linarith)
end GlobalTheory

-- Prove2me | solution 1 for GlobalTheory.SpanCompare.form_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:06:55.712713+00:00
-- url     : https://prove2.me/submissions/3258faa8-84ff-4078-99bc-fcb701954338

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDecompositionComparison
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_SpanCompare_form_sum_sum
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
open Matrix ComplexConjugate
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SpanCompare
namespace GlobalTheory.SpanCompare
theorem _root_.solution {n ι Tau : Type*} [Fintype n] [Fintype Tau] {d : Tau → ℕ} (v : ι → n → ℂ)
    (G : Matrix n n ℂ) (A : ∀ τ, Matrix (Fin (d τ)) (Fin (d τ)) ℂ)
    (x : ∀ τ, ι → Fin (d τ) → ℂ)
    (h : ∀ i i', HermFrame.form G (v i) (v i') = ∑ τ, HermFrame.form (A τ) (x τ i) (x τ i'))
    (s : Finset ι) (c : ι → ℂ) :
    HermFrame.form G (∑ i ∈ s, c i • v i) (∑ j ∈ s, c j • v j) =
      ∑ τ, HermFrame.form (A τ) (∑ i ∈ s, c i • x τ i) (∑ j ∈ s, c j • x τ j) := by
  simp only [form_sum_sum, h, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
end GlobalTheory.SpanCompare

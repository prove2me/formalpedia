-- Prove2me | solution 1 for GlobalTheory.SpanCompare.posSemidef_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:27.961975+00:00
-- url     : https://prove2.me/submissions/27889812-303c-4a64-921a-3f08bc645f19

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDecompositionComparison
import Theorems.hex_4e.hex_80.Thm_GlobalTheory_SpanCompare_form_comb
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
theorem _root_.solution : ∀ {g : ℕ} {ι Tau : Type} [Fintype Tau] {d : Tau → ℕ} (v : ι → Fin g → ℂ), Submodule.span ℂ (Set.range v) = ⊤ → ∀ (Gm Gm' : Matrix (Fin g) (Fin g) ℂ), Gm.IsHermitian → Gm'.IsHermitian → ∀ (A A' : ∀ τ, Matrix (Fin (d τ)) (Fin (d τ)) ℂ) (x : ∀ τ, ι → Fin (d τ) → ℂ), (∀ i i', HermFrame.form Gm (v i) (v i') = ∑ τ, HermFrame.form (A τ) (x τ i) (x τ i')) → (∀ i i', HermFrame.form Gm' (v i) (v i') = ∑ τ, HermFrame.form (A' τ) (x τ i) (x τ i')) → ∀ (K : ℝ), (∀ τ, (((K : ℂ) • A' τ) - A τ).PosSemidef) → (((K : ℂ) • Gm') - Gm).PosSemidef := by
  intro g ι Tau _ d v hv Gm Gm' hG hG' A A' x h h' K hK
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((hG'.smul (show star (K : ℂ) = K from Complex.conj_ofReal K)).sub hG) fun w => ?_
  have hw : star w ∈ Submodule.span ℂ (Set.range v) := by rw [hv]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  rw [Finsupp.sum] at hc
  have e : ∀ {m : Type} [Fintype m] (M M' : Matrix m m ℂ) (z : m → ℂ),
      HermFrame.form ((K : ℂ) • M' - M) z z =
        K * HermFrame.form M' z z - HermFrame.form M z z := fun M M' z => by
    simp [HermFrame.form, sub_mulVec, smul_mulVec]
  have h0 : star w ⬝ᵥ ((K : ℂ) • Gm' - Gm) *ᵥ w =
      HermFrame.form ((K : ℂ) • Gm' - Gm) (star w) (star w) := by simp [HermFrame.form]
  rw [h0, e, ← hc, form_comb v Gm A x h, form_comb v Gm' A' x h', Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun τ _ => ?_
  rw [← e]
  simpa only [HermFrame.form, star_star] using
    (hK τ).dotProduct_mulVec_nonneg (star (∑ i ∈ c.support, c i • x τ i))
end GlobalTheory.SpanCompare

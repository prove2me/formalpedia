-- Prove2me | solution 1 for GlobalTheory.IwahoriEigen.exists_root_of_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:07:43.53904+00:00
-- url     : https://prove2.me/submissions/5a387371-db0a-4427-a140-d7731c369cf9

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Theorems.hex_5e.hex_6d.Thm_GlobalTheory_IwahoriEigen_hensel_of_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
namespace GlobalTheory.IwahoriEigen
theorem _root_.solution {O : Type*} [CommRing O] [IsLocalRing O] (ϖ : O)
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) [IsAdicComplete (Ideal.span {ϖ}) O]
    (P : O[X]) (i b e : ℕ) (u w : Oˣ)
    (h0 : P.coeff i * (ϖ ^ b) ^ i = u * ϖ ^ e)
    (h1 : P.coeff (i + 1) * (ϖ ^ b) ^ (i + 1) = w * ϖ ^ e)
    (h2 : ∀ j, j ≠ i → j ≠ i + 1 → ϖ ^ (e + 1) ∣ P.coeff j * (ϖ ^ b) ^ j) :
    ∃ y : O, IsUnit y ∧ P.IsRoot (ϖ ^ b * y) := by
  have hd : C (ϖ ^ (e + 1)) ∣ P.comp (C (ϖ ^ b) * X) -
      (monomial i (u * ϖ ^ e) + monomial (i + 1) (w * ϖ ^ e)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub, comp_C_mul_X_coeff, coeff_add, coeff_monomial, coeff_monomial]
    by_cases hj : j = i
    · subst hj
      simp [h0]
    by_cases hj' : j = i + 1
    · subst hj'
      simp [h1]
    rw [if_neg (Ne.symm hj), if_neg (Ne.symm hj')]
    simpa using h2 j hj hj'
  obtain ⟨R, hR⟩ := hd
  set y₀ : Oˣ := -(u * w⁻¹) with hy₀
  have hy : (u : O) + w * y₀ = 0 := by
    have : (w : O) * (w⁻¹ : Oˣ) = 1 := w.mul_inv
    rw [hy₀]
    push_cast
    linear_combination (-(u : O)) * this
  have hm : ∀ z : O, ϖ * z ∈ Ideal.span {ϖ} := fun z =>
    Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  obtain ⟨y, hy1, hy2⟩ := hensel_of_complete (Ideal.span {ϖ})
    (X ^ i * (C (u : O) + C (w : O) * X) + C ϖ * R) (y₀ : O) (by simpa [hy] using hm _) (by
      have : eval (y₀ : O) (derivative (X ^ i * (C (u : O) + C (w : O) * X) + C ϖ * R)) =
          (y₀ : O) ^ i * w + ϖ * eval (y₀ : O) (derivative R) := by
        simp [derivative_mul, hy, mul_comm (w : O) ((y₀ : O) ^ i)]
      rw [this, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (hm _), add_zero]
      exact ((y₀.isUnit.pow i).mul w.isUnit).map _)
  refine ⟨y, ?_, ?_⟩
  · by_contra hn
    have h3 : y ∈ IsLocalRing.maximalIdeal O := hn
    have h4 : y - y₀ ∈ IsLocalRing.maximalIdeal O :=
      (Ideal.span_singleton_le_iff_mem _).2 hϖ hy2
    have h5 := sub_mem h3 h4
    rw [sub_sub_cancel] at h5
    exact h5 y₀.isUnit
  · have h3 := congrArg (eval y) hR
    have h4 : y ^ i * (u + w * y) + ϖ * eval y R = 0 := by simpa using hy1
    simp only [eval_sub, eval_comp, eval_mul, eval_C, eval_X, eval_add, eval_monomial] at h3
    rw [IsRoot.def]
    linear_combination h3 + ϖ ^ e * h4
end GlobalTheory.IwahoriEigen

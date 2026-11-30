-- Prove2me | solution 1 for GlobalTheory.HookKill.altCoeff_pw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:33.691182+00:00
-- url     : https://prove2.me/submissions/93b003f5-7e50-48e4-a208-28224f0f0386

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther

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
open GlobalTheory GlobalTheory.HookKill
namespace GlobalTheory.HookKill
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (k : ℕ) (G : MvPolynomial (ι × Fin N) ℝ) (m : Fin N → ℕ) :
    altCoeff (Function.update n τ m) (pw N τ k * G)
      = ∑ c : Fin N, if k ≤ m c then
          altCoeff (Function.update n τ (Function.update m c (m c - k))) G else 0 := by
  unfold altCoeff pw
  have : ∀ (c : Fin N) (a b : ℝ), (if k ≤ m c then a * b else 0) = a * if k ≤ m c then b else 0 := by
    intro c a b; split_ifs <;> simp
  simp only [this]
  rw [← Finset.mul_sum]
  congr 1
  have h2 : ∀ (c : Fin N) (f : (ι → Equiv.Perm (Fin N)) → ℝ),
      (if k ≤ m c then ∑ σ, f σ else 0) = ∑ σ, if k ≤ m c then f σ else 0 := by
    intro c f; split_ifs <;> simp
  simp only [h2, this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_mul, coeff_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (σ τ) _)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  have h3 : (Finsupp.single (τ, i) k ≤ Finsupp.equivFunOnFinite.symm
      (fun x : ι × Fin N => Function.update n τ m x.1 (σ x.1 x.2))) ↔ k ≤ m (σ τ i) := by
    rw [Finsupp.single_le_iff]; simp
  simp only [h3]
  split_ifs with h
  · rw [one_mul]
    congr 1
    ext ⟨t, j⟩
    by_cases ht : t = τ
    · subst ht
      by_cases hj : j = i
      · subst hj; simp
      · have : σ t j ≠ σ t i := fun h => hj ((σ t).injective h)
        simp [hj, this]
    · simp [ht]
  · rfl
end GlobalTheory.HookKill

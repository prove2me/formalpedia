-- Prove2me | solution 1 for Helfgott.layer_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T10:05:22.695779+00:00
-- url     : https://prove2.me/submissions/4e134ced-2da2-4db5-83ad-70f80f9d9150

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

/-
Direct port of `layer_le` from calr3/ternary-goldbach MinorArcs/Prop1312.lean.
Pure measure-theory induction using setIntegral_union.
-/

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ} (hu : Integrable u μ) (huv : Integrable (fun ω => u ω * v ω) μ)
    (hu0 : ∀ ω, 0 ≤ u ω) {M : ℕ → Set Ω} (hM : ∀ n, MeasurableSet (M n))
    (hmono : Monotone M)
    {g : ℕ → ℝ} {r₀ K : ℕ} (hv : ∀ n, r₀ ≤ n → n < K → ∀ ω ∉ M n, v ω ≤ g n) :
    ∀ k, r₀ ≤ k → k ≤ K → ∫ ω in (M r₀)ᶜ, u ω * v ω ∂μ ≤
      ∑ n ∈ Finset.Ico r₀ k, g n * ((∫ ω in M (n + 1), u ω ∂μ) - ∫ ω in M n, u ω ∂μ) +
        ∫ ω in (M k)ᶜ, u ω * v ω ∂μ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hkK
    have ih' := ih (by omega)
    rw [sum_Ico_succ_top hk]
    have hsplit : (M k)ᶜ = (M (k + 1) \ M k) ∪ (M (k + 1))ᶜ := by
      ext ω; simp only [mem_compl_iff, mem_union, mem_sdiff]
      have hmono' : ω ∈ M k → ω ∈ M (k + 1) := fun h => hmono (show k ≤ k + 1 by omega) h
      tauto
    have hdisj : Disjoint (M (k + 1) \ M k) (M (k + 1))ᶜ :=
      disjoint_compl_right.mono_left sdiff_subset
    have e1 : ∫ ω in (M k)ᶜ, u ω * v ω ∂μ =
        (∫ ω in M (k + 1) \ M k, u ω * v ω ∂μ) + ∫ ω in (M (k + 1))ᶜ, u ω * v ω ∂μ := by
      rw [hsplit, setIntegral_union hdisj (hM _).compl huv.integrableOn huv.integrableOn]
    have e2 : ∫ ω in M (k + 1), u ω ∂μ =
        (∫ ω in M k, u ω ∂μ) + ∫ ω in M (k + 1) \ M k, u ω ∂μ := by
      have hset : M (k + 1) = M k ∪ (M (k + 1) \ M k) := (union_sdiff_cancel (hmono (by omega))).symm
      conv_lhs => rw [hset]
      rw [setIntegral_union disjoint_sdiff_right ((hM _).diff (hM _)) hu.integrableOn hu.integrableOn]
    have h3 : ∫ ω in M (k + 1) \ M k, u ω * v ω ∂μ ≤
        ∫ ω in M (k + 1) \ M k, g k * u ω ∂μ := by
      refine setIntegral_mono_on huv.integrableOn (hu.integrableOn.const_mul _)
        ((hM _).diff (hM _)) fun ω hω => ?_
      rw [mul_comm (g k)]
      exact mul_le_mul_of_nonneg_left (hv k hk (by omega) ω hω.2) (hu0 ω)
    rw [integral_const_mul] at h3
    have e4 : g k * ((∫ ω in M (k + 1), u ω ∂μ) - ∫ ω in M k, u ω ∂μ) =
        g k * ∫ ω in M (k + 1) \ M k, u ω ∂μ := by rw [e2]; ring
    linarith

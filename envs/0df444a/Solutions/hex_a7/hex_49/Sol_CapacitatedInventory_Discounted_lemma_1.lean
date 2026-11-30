-- Prove2me | solution 1 for CapacitatedInventory.Discounted.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:35:25.451331+00:00
-- url     : https://prove2.me/submissions/c234507f-095a-4042-b278-dac8c294bdbc

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (p : ℕ)
    (h_indep : iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (h_nonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (h_moments : ∀ q : ℕ, q ≤ p → Integrable (fun ω => X 0 ω ^ q) P) :
    ∀ q : ℕ, q ≤ p → ∃ C : ℝ, ∀ i : ℕ, 1 ≤ i →
      ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range i, X j ω) ^ q) ∂P ≤
        ENNReal.ofReal (C * (i : ℝ) ^ q) := by
  intro q hq
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0
    refine ⟨1, fun i hi => ?_⟩
    simp
  refine ⟨∫ ω, X 0 ω ^ q ∂P, fun i hi => ?_⟩
  have hid : ∀ j, IdentDistrib (fun ω => X j ω ^ q) (fun ω => X 0 ω ^ q) P P :=
    fun j => (h_ident j).comp (u := fun x : ℝ => x ^ q) (by fun_prop)
  have hint : ∀ j, Integrable (fun ω => X j ω ^ q) P :=
    fun j => (hid j).integrable_iff.mpr (h_moments q hq)
  have hall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X j ω := ae_all_iff.mpr h_nonneg
  have hpt : ∀ᵐ ω ∂P, (∑ j ∈ Finset.range i, X j ω) ^ q ≤
      (i : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range i, X j ω ^ q := by
    filter_upwards [hall] with ω hω
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    have := pow_sum_le_card_mul_sum_pow (s := Finset.range i) (f := fun j => X j ω)
      (fun j _ => hω j) n
    simpa using this
  have hint2 : Integrable (fun ω => (i : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range i, X j ω ^ q) P :=
    (integrable_finsetSum _ (fun j _ => hint j)).const_mul _
  have hnn : 0 ≤ᵐ[P] (fun ω => (i : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range i, X j ω ^ q) := by
    filter_upwards [hall] with ω hω
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => pow_nonneg (hω j) _)
  calc ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range i, X j ω) ^ q) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((i : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range i, X j ω ^ q) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hpt] with ω hω
        exact ENNReal.ofReal_le_ofReal hω
    _ = ENNReal.ofReal (∫ ω, (i : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range i, X j ω ^ q ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint2 hnn).symm
    _ = ENNReal.ofReal ((∫ ω, X 0 ω ^ q ∂P) * (i : ℝ) ^ q) := by
        congr 1
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hint j)]
        simp_rw [fun j => (hid j).integral_eq]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring

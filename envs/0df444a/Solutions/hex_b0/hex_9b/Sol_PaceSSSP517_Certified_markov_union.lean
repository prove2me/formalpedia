-- Prove2me | solution 1 for PaceSSSP517.Certified.markov_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:37:15.885052+00:00
-- url     : https://prove2.me/submissions/6601c953-ed06-4d60-9d03-4a7050c28d7d

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
theorem pmf_toOuterMeasure_le_one_mu {γ : Type*} (p : PMF γ) (s : Set γ) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).mpr (Set.subset_univ _)
open PaceSSSP517.Certified in
theorem solution {α β : Type*} (x₀ : α) (κ : α → PMF β) (f : α → β → α)
    (μ : ℕ → PMF α) (h0 : μ 0 = PMF.pure x₀)
    (hs : ∀ r, μ (r + 1) = (μ r).bind (fun a => (κ a).map (f a)))
    (Inv : ℕ → α → Prop) (δ : ℝ≥0∞) (hInv0 : Inv 0 x₀)
    (hstep : ∀ r a, Inv r a → probability (κ a) {b | ¬ Inv (r + 1) (f a b)} ≤ δ) (r : ℕ) :
    probability (μ r) {a | ¬ Inv r a} ≤ r * δ := by
  classical
  induction r with
  | zero =>
    simp only [probability, h0, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hInv0]
  | succ r ih =>
    simp only [probability] at ih hstep ⊢
    rw [hs r, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]
    have hpt : ∀ a, μ r a * (κ a).toOuterMeasure (f a ⁻¹' {a' | ¬ Inv (r + 1) a'}) ≤
        μ r a * δ + {a | ¬ Inv r a}.indicator (μ r) a := by
      intro a
      by_cases ha : Inv r a
      · have h1 := hstep r a ha
        have : (f a ⁻¹' {a' | ¬ Inv (r + 1) a'}) = {b | ¬ Inv (r + 1) (f a b)} := rfl
        rw [this]
        calc μ r a * (κ a).toOuterMeasure {b | ¬ Inv (r + 1) (f a b)} ≤ μ r a * δ :=
              mul_le_mul' le_rfl h1
          _ ≤ _ := le_self_add
      · have hind : {a | ¬ Inv r a}.indicator (μ r) a = μ r a := by
          simp [Set.indicator, ha]
        rw [hind]
        calc μ r a * (κ a).toOuterMeasure (f a ⁻¹' {a' | ¬ Inv (r + 1) a'}) ≤ μ r a * 1 :=
              mul_le_mul' le_rfl (pmf_toOuterMeasure_le_one_mu _ _)
          _ = μ r a := mul_one _
          _ ≤ _ := le_add_self
    calc ∑' a, μ r a * (κ a).toOuterMeasure (f a ⁻¹' {a' | ¬ Inv (r + 1) a'})
        ≤ ∑' a, (μ r a * δ + {a | ¬ Inv r a}.indicator (μ r) a) := ENNReal.tsum_le_tsum hpt
      _ = (∑' a, μ r a) * δ + (μ r).toOuterMeasure {a | ¬ Inv r a} := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
      _ = δ + (μ r).toOuterMeasure {a | ¬ Inv r a} := by rw [PMF.tsum_coe, one_mul]
      _ ≤ δ + r * δ := add_le_add le_rfl ih
      _ = ((r + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_uniform_over_theta_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:07:41.908056+00:00
-- url     : https://prove2.me/submissions/bd5e103e-2afb-4acd-b752-c02459ef9117

import Mathlib

open MeasureTheory in
theorem solution {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ι → ℝ) (P : Ω → ι → ℝ → ℝ) (ε : ℝ → ℝ → ℝ) (G : ℝ → ℝ → Set Ω)
    (hG : ∀ θ δ', 0 < θ → 0 < δ' → μ.real (G θ δ')ᶜ ≤ δ')
    (hGsub : ∀ θ δ', ∀ ω ∈ G θ δ', ∀ i, F ω i ≤ P ω i θ + ε θ δ')
    (hP : ∀ ω i, Monotone (P ω i))
    (hε : ∀ θ₁ θ₂ d₁ d₂, 0 < θ₁ → θ₁ ≤ θ₂ → 0 < d₁ → d₁ ≤ d₂ → ε θ₂ d₂ ≤ ε θ₁ d₁)
    (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ θ, 0 < θ → θ ≤ 1 → ∀ i,
      F ω i ≤ P ω i θ + ε (θ / 2) (δ * θ / 4)} := by
  set T : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j with hT
  have hT0 : ∀ j, 0 < T j := fun j => by positivity
  set E : Set Ω := ⋂ j, G (T j) (δ * T j / 2) with hE
  -- the intersection lies inside the target set
  have hsub : E ⊆ {ω | ∀ θ, 0 < θ → θ ≤ 1 → ∀ i,
      F ω i ≤ P ω i θ + ε (θ / 2) (δ * θ / 4)} := by
    intro ω hω θ hθ0 hθ1 i
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show 1 ≤ 1 / θ by
      rw [le_div_iff₀ hθ0]; linarith) (show (1 : ℝ) < 2 by norm_num)
    have hTn : T (n + 1) = 1 / 2 ^ (n + 1) := by simp [hT, one_div, inv_pow]
    have hup : T (n + 1) ≤ θ := by
      rw [hTn, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hθ0] at hn2; linarith
    have hlo : θ / 2 ≤ T (n + 1) := by
      rw [hTn, le_div_iff₀ (by positivity), pow_succ]
      rw [le_div_iff₀ hθ0] at hn1; nlinarith
    have h1 := hGsub _ _ ω (Set.mem_iInter.1 hω (n + 1)) i
    have h2 := hP ω i hup
    have h3 := hε (θ / 2) (T (n + 1)) (δ * θ / 4) (δ * T (n + 1) / 2) (by positivity) hlo
      (by positivity) (by nlinarith)
    linarith
  -- measure of the complement
  have hcomp : μ Eᶜ ≤ ENNReal.ofReal δ := by
    rw [hE, Set.compl_iInter]
    calc μ (⋃ j, (G (T j) (δ * T j / 2))ᶜ) ≤ ∑' j, μ (G (T j) (δ * T j / 2))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (δ * T j / 2) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          have := hG (T j) (δ * T j / 2) (hT0 j) (by have := hT0 j; positivity)
          rw [Measure.real] at this
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal this
      _ = ENNReal.ofReal (∑' j, δ * T j / 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hT0 j; positivity)]
          exact (summable_geometric_two.mul_left δ).div_const 2
      _ = ENNReal.ofReal δ := by
          congr 1
          rw [tsum_div_const, tsum_mul_left, hT]
          simp only [one_div]
          rw [tsum_geometric_inv_two]; ring
  -- conclude
  have hone : (1 : ENNReal) ≤ μ {ω | ∀ θ, 0 < θ → θ ≤ 1 → ∀ i,
      F ω i ≤ P ω i θ + ε (θ / 2) (δ * θ / 4)} + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ E + μ Eᶜ := by rw [← Set.union_compl_self E]; exact measure_union_le _ _
      _ ≤ _ := add_le_add (measure_mono hsub) hcomp
  rw [Measure.real]
  have hfin := measure_ne_top μ {ω | ∀ θ, 0 < θ → θ ≤ 1 → ∀ i,
      F ω i ≤ P ω i θ + ε (θ / 2) (δ * θ / 4)}
  have := ENNReal.toReal_mono (by simp [hfin]) hone
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at this
  simp at this
  linarith

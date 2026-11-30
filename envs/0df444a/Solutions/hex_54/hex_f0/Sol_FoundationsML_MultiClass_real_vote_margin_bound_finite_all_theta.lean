-- Prove2me | solution 1 for FoundationsML.MultiClass.real_vote_margin_bound_finite_all_theta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:35.338609+00:00
-- url     : https://prove2.me/submissions/87708bd8-6fbb-40f2-80cc-9844c2578abb

import Mathlib
import Theorems.hex_b2.hex_5d.Thm_FoundationsML_MultiClass_real_vote_margin_bound_finite_fixed_theta
import Theorems.hex_93.hex_89.Thm_FoundationsML_MultiClass_margin_bound_uniform_over_theta_dyadic

open Classical MeasureTheory Finset in
theorem solution {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hb : ∀ j x, -1 ≤ h j x ∧ h j x ≤ 1) (hmeas : ∀ j, Measurable (h j))
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => D).real
      {S | ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          (2 * Real.exp (-(N * (θ / 2) ^ 2 / 8)) +
            Real.sqrt (Real.log (Fintype.card J ^ N / (δ * θ / 4)) / (2 * m)))} := by
  set ι := {a : J → ℝ // (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1}
  set F : (Fin m → X × Bool) → ι → ℝ := fun _ a =>
    D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a.1 j * h j z.1 ≤ 0} with hF
  set P : (Fin m → X × Bool) → ι → ℝ → ℝ := fun S a θ =>
    (1 / (m : ℝ)) * ((univ.filter fun i =>
      (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a.1 j * h j (S i).1 ≤ θ).card : ℝ) with hP
  set ε : ℝ → ℝ → ℝ := fun θ d => 2 * Real.exp (-(N * θ ^ 2 / 8)) +
    Real.sqrt (Real.log (Fintype.card J ^ N / d) / (2 * m)) with hε
  have hex := fun θ d (hθ : 0 < θ) (hd : 0 < d) =>
    FoundationsML.MultiClass.real_vote_margin_bound_finite_fixed_theta D h hb hmeas m N hm hN θ hθ
      d hd
  set G : ℝ → ℝ → Set (Fin m → X × Bool) := fun θ d =>
    if hθd : 0 < θ ∧ 0 < d then Classical.choose (hex θ d hθd.1 hθd.2) else ∅ with hG
  have hGprob : ∀ θ d, 0 < θ → 0 < d →
      (Measure.pi fun _ : Fin m => D).real (G θ d)ᶜ ≤ d := by
    intro θ d hθ hd
    have hc := Classical.choose_spec (hex θ d hθ hd)
    simp only [hG, dif_pos (And.intro hθ hd)]
    rw [measureReal_compl hc.1, probReal_univ]
    linarith [hc.2.1]
  have hGsub : ∀ θ d, ∀ ω ∈ G θ d, ∀ i, F ω i ≤ P ω i θ + ε θ d := by
    intro θ d ω hω i
    by_cases hθd : 0 < θ ∧ 0 < d
    · have hc := Classical.choose_spec (hex θ d hθd.1 hθd.2)
      simp only [hG, dif_pos hθd] at hω
      have := hc.2.2 ω hω i.1 i.2.1 i.2.2
      simp only [hF, hP, hε]
      linarith
    · simp only [hG, dif_neg hθd] at hω
      exact absurd hω (Set.notMem_empty ω)
  have hPmono : ∀ ω i, Monotone (P ω i) := by
    intro ω i θ₁ θ₂ h12
    simp only [hP]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast card_le_card (fun k hk => by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, le_trans hk.2 h12⟩)
  have hεmono : ∀ θ₁ θ₂ d₁ d₂, 0 < θ₁ → θ₁ ≤ θ₂ → 0 < d₁ → d₁ ≤ d₂ → ε θ₂ d₂ ≤ ε θ₁ d₁ := by
    intro θ₁ θ₂ d₁ d₂ h1 h12 hd1 hd12
    simp only [hε]
    have hK : (0 : ℝ) < Fintype.card J ^ N := by
      have : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
      positivity
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      have : θ₁ ^ 2 ≤ θ₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
      have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left this hNR
      linarith
    · apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.log_le_log (div_pos hK (lt_of_lt_of_le hd1 hd12))
      exact div_le_div_of_nonneg_left hK.le hd1 hd12
  have key := FoundationsML.MultiClass.margin_bound_uniform_over_theta_dyadic
    (Measure.pi fun _ : Fin m => D) F P ε G hGprob hGsub hPmono hεmono δ hδ
  refine le_trans key (le_of_eq ?_)
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, hF, hP, hε]
  constructor
  · intro H θ hθ hθ1 a ha0 ha1
    exact H θ hθ hθ1 ⟨a, ha0, ha1⟩
  · intro H θ hθ hθ1 i
    exact H θ hθ hθ1 i.1 i.2.1 i.2.2

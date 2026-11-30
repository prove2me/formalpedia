-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_loss_decoding_margin_bound_finite_all_theta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:53.757881+00:00
-- url     : https://prove2.me/submissions/6aafd8bb-7195-41ec-8dd4-3f930122699d

import Mathlib
import Theorems.hex_e4.hex_32.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_margin_bound_finite
import Theorems.hex_93.hex_89.Thm_FoundationsML_MultiClass_margin_bound_uniform_over_theta_dyadic

open MeasureTheory Finset in
theorem solution {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype J] [Nonempty J]
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (h : J → X → Fin ℓ → ℝ) (hh : ∀ j x s, h j x s = 1 ∨ h j x s = -1)
    (hmeas : ∀ j s, Measurable fun x => h j x s)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    let nuS : ℝ → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℝ := fun η Mr F =>
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * F s))))
    let margS : ℝ → (Fin ℓ → ℝ) → Y → ℝ := fun η F y =>
      (1 / 2) * (nuS η (M y) F - (univ.erase y).sup' univ_nontrivial.erase_nonempty
        (fun r => nuS η (M r) F))
    1 - δ ≤ (Measure.pi fun _ : Fin m => D).real
      {S | ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ η : ℝ, 0 < η → ∀ α : J → ℝ, (∀ j, 0 ≤ α j) →
        ∑ j, α j = 1 →
        D.real {z | margS η (fun s => ∑ j, α j * h j z.1 s) z.2 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            margS η (fun s => ∑ j, α j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) +
          (4 * ℓ * Real.exp (-(N * (θ / 2 / 4) ^ 2 / 2)) +
            Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 2 / 4) ^ 2)⌉₊ * Fintype.card J ^ N /
              (δ * θ / 4)) / (2 * m)))} := by
  intro nuS margS
  set ι := {p : ℝ × (J → ℝ) // 0 < p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j = 1}
  set F : (Fin m → X × Y) → ι → ℝ := fun _ p =>
    D.real {z | margS p.1.1 (fun s => ∑ j, p.1.2 j * h j z.1 s) z.2 ≤ 0} with hF
  set P : (Fin m → X × Y) → ι → ℝ → ℝ := fun S p θ =>
    (1 / (m : ℝ)) * ((univ.filter fun i =>
      margS p.1.1 (fun s => ∑ j, p.1.2 j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) with hP
  set ε : ℝ → ℝ → ℝ := fun θ d => 4 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) +
    Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ * Fintype.card J ^ N / d) /
      (2 * m)) with hε
  have hex : ∀ θ d, 0 < θ → 0 < d → ∃ E : Set (Fin m → X × Y), MeasurableSet E ∧
      1 - d ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ η : ℝ, 0 < η → ∀ α : J → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
        D.real {z | margS η (fun s => ∑ j, α j * h j z.1 s) z.2 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            margS η (fun s => ∑ j, α j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) +
          4 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) +
          Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ * Fintype.card J ^ N / d) /
            (2 * m)) := fun θ d hθ hd =>
    FoundationsML.MultiClass.ecoc_loss_decoding_margin_bound_finite D ℓ hℓ M hM h hh hmeas
      m N hm hN θ hθ d hd
  set G : ℝ → ℝ → Set (Fin m → X × Y) := fun θ d =>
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
      have := hc.2.2 ω hω i.1.1 i.2.1 i.1.2 i.2.2.1 i.2.2.2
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
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  have hεmono : ∀ θ₁ θ₂ d₁ d₂, 0 < θ₁ → θ₁ ≤ θ₂ → 0 < d₁ → d₁ ≤ d₂ → ε θ₂ d₂ ≤ ε θ₁ d₁ := by
    intro θ₁ θ₂ d₁ d₂ h1 h12 hd1 hd12
    simp only [hε]
    have hJ : (0 : ℝ) < Fintype.card J ^ N := by
      have : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
      positivity
    have hsq : (θ₁ / 4) ^ 2 ≤ (θ₂ / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hsq hNR
      linarith
    · apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc2 : ⌈Real.log ℓ / (2 * (θ₂ / 4) ^ 2)⌉₊ ≤ ⌈Real.log ℓ / (2 * (θ₁ / 4) ^ 2)⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_left hlogℓ.le (by positivity) (by linarith))
      have hc2pos : (0 : ℝ) < ⌈Real.log ℓ / (2 * (θ₂ / 4) ^ 2)⌉₊ := by
        have hθ2 : 0 < θ₂ := by linarith
        have : 0 < ⌈Real.log ℓ / (2 * (θ₂ / 4) ^ 2)⌉₊ := Nat.ceil_pos.2 (by positivity)
        exact_mod_cast this
      have hd2 : 0 < d₂ := lt_of_lt_of_le hd1 hd12
      apply Real.log_le_log (by positivity)
      calc (⌈Real.log ℓ / (2 * (θ₂ / 4) ^ 2)⌉₊ : ℝ) * Fintype.card J ^ N / d₂
          ≤ (⌈Real.log ℓ / (2 * (θ₁ / 4) ^ 2)⌉₊ : ℝ) * Fintype.card J ^ N / d₂ := by
            apply div_le_div_of_nonneg_right _ hd2.le
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) hJ.le
        _ ≤ (⌈Real.log ℓ / (2 * (θ₁ / 4) ^ 2)⌉₊ : ℝ) * Fintype.card J ^ N / d₁ :=
            div_le_div_of_nonneg_left (by positivity) hd1 hd12
  have key := FoundationsML.MultiClass.margin_bound_uniform_over_theta_dyadic
    (Measure.pi fun _ : Fin m => D) F P ε G hGprob hGsub hPmono hεmono δ hδ
  refine le_trans key (le_of_eq ?_)
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, hF, hP, hε]
  constructor
  · intro H θ hθ hθ1 η hη α hα0 hα1
    exact H θ hθ hθ1 ⟨(η, α), hη, hα0, hα1⟩
  · intro H θ hθ hθ1 i
    exact H θ hθ hθ1 i.1.1 i.2.1 i.1.2 i.2.2.1 i.2.2.2

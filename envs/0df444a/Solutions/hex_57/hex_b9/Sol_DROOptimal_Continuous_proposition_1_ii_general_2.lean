-- Prove2me | solution 2 for DROOptimal.Continuous.proposition_1_ii_general
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:37:11.263313+00:00
-- url     : https://prove2.me/submissions/5002f25f-b4e0-4a22-a7a0-6387b6453e54

import Mathlib
import Definitions.hex_c1.hex_5d.Def_DROOptimal_Continuous_Setting

open DROOptimal
open DROOptimal.Continuous

section Aux
open MeasureTheory InformationTheory
open scoped ENNReal NNReal

section
variable {α : Type*} [MeasurableSpace α]

lemma klDiv_restrict_add (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    klDiv μ ν = klDiv (μ.restrict A) (ν.restrict A) + klDiv (μ.restrict Aᶜ) (ν.restrict Aᶜ) := by
  by_cases h : μ ≪ ν
  · have key : ∀ s, MeasurableSet s → klDiv (μ.restrict s) (ν.restrict s) =
        ∫⁻ x in s, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν := by
      intro s hs
      rw [klDiv_eq_lintegral_klFun_of_ac (h.restrict s)]
      have hμ : μ.restrict s = (ν.restrict s).withDensity (μ.rnDeriv ν) := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
        rw [restrict_withDensity hs]
      apply lintegral_congr_ae
      rw [hμ]
      filter_upwards [Measure.rnDeriv_withDensity (ν.restrict s)
        (Measure.measurable_rnDeriv μ ν)] with x hx
      rw [hx]
    rw [key A hA, key Aᶜ hA.compl, lintegral_add_compl _ hA, klDiv_eq_lintegral_klFun_of_ac h]
  · rw [klDiv_of_not_ac h]
    by_cases h1 : μ.restrict A ≪ ν.restrict A
    · by_cases h2 : μ.restrict Aᶜ ≪ ν.restrict Aᶜ
      · exfalso; apply h
        rw [← Measure.restrict_add_restrict_compl (μ := μ) hA]
        exact (h1.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).add_left
          (h2.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
      · rw [klDiv_of_not_ac h2]; simp
    · rw [klDiv_of_not_ac h1]; simp

end

variable {Ξ : Type*} [MeasurableSpace Ξ]

noncomputable def jointLaw (a b : ℝ≥0) (P0 P1 : Measure Ξ) : Measure (Bool × Ξ) :=
  a • P0.map (Prod.mk false) + b • P1.map (Prod.mk true)

lemma snd_jointLaw (P0 P1 : Measure Ξ) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (a b : ℝ≥0) :
    (jointLaw a b P0 P1).map Prod.snd = a • P0 + b • P1 := by
  unfold jointLaw
  rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left]
  simp [Function.comp_def]

instance (a b : ℝ≥0) (P0 P1 : Measure Ξ) [IsFiniteMeasure P0] [IsFiniteMeasure P1] :
    IsFiniteMeasure (jointLaw a b P0 P1) := by
  unfold jointLaw; infer_instance

lemma restrict_false (a b : ℝ≥0) (P0 P1 : Measure Ξ) :
    (jointLaw a b P0 P1).restrict (Prod.fst ⁻¹' {false}) = a • P0.map (Prod.mk false) := by
  have hA : MeasurableSet (Prod.fst ⁻¹' {false} : Set (Bool × Ξ)) :=
    measurable_fst (measurableSet_singleton _)
  ext s hs
  have h1 : MeasurableSet (s ∩ Prod.fst ⁻¹' {false}) := hs.inter hA
  have h2 : Prod.mk false ⁻¹' (s ∩ Prod.fst ⁻¹' {false}) = Prod.mk false ⁻¹' s := by
    ext x; simp
  have h3 : Prod.mk true ⁻¹' (s ∩ Prod.fst ⁻¹' {false}) = (∅ : Set Ξ) := by
    ext x; simp
  simp [jointLaw, Measure.restrict_apply hs, Measure.map_apply measurable_prodMk_left h1,
    Measure.map_apply measurable_prodMk_left hs, h2, h3]

lemma restrict_true (a b : ℝ≥0) (P0 P1 : Measure Ξ) :
    (jointLaw a b P0 P1).restrict (Prod.fst ⁻¹' {false})ᶜ = b • P1.map (Prod.mk true) := by
  have hA : MeasurableSet (Prod.fst ⁻¹' {false} : Set (Bool × Ξ))ᶜ :=
    (measurable_fst (measurableSet_singleton _)).compl
  ext s hs
  have h1 : MeasurableSet (s ∩ (Prod.fst ⁻¹' {false})ᶜ) := hs.inter hA
  have h2 : Prod.mk true ⁻¹' (s ∩ (Prod.fst ⁻¹' {false})ᶜ) = Prod.mk true ⁻¹' s := by
    ext x; simp
  have h3 : Prod.mk false ⁻¹' (s ∩ (Prod.fst ⁻¹' {false})ᶜ) = (∅ : Set Ξ) := by
    ext x; simp
  simp [jointLaw, Measure.restrict_apply hs, Measure.map_apply measurable_prodMk_left h1,
    Measure.map_apply measurable_prodMk_left hs, h2, h3]

lemma klDiv_jointLaw (a b : ℝ≥0) (P'0 P0 P'1 P1 : Measure Ξ) [IsProbabilityMeasure P'0]
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P'1] [IsProbabilityMeasure P1] :
    klDiv (jointLaw a b P'0 P'1) (jointLaw a b P0 P1) ≤ a * klDiv P'0 P0 + b * klDiv P'1 P1 := by
  have hA : MeasurableSet (Prod.fst ⁻¹' {false} : Set (Bool × Ξ)) :=
    measurable_fst (measurableSet_singleton _)
  rw [klDiv_restrict_add _ _ hA, restrict_false, restrict_false, restrict_true, restrict_true,
    klDiv_smul_same, klDiv_smul_same]
  gcongr
  · exact (klDiv_map_le _ _ measurable_prodMk_left).trans le_rfl
  · exact (klDiv_map_le _ _ measurable_prodMk_left).trans le_rfl

lemma mix_le (a b : ℝ≥0) (P'0 P0 P'1 P1 : Measure Ξ) [IsProbabilityMeasure P'0]
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P'1] [IsProbabilityMeasure P1] :
    klDiv (a • P'0 + b • P'1) (a • P0 + b • P1) ≤ a * klDiv P'0 P0 + b * klDiv P'1 P1 := by
  rw [← snd_jointLaw P'0 P'1 a b, ← snd_jointLaw P0 P1 a b]
  exact (klDiv_map_le _ _ measurable_snd).trans (klDiv_jointLaw a b _ _ _ _)

end Aux

open MeasureTheory in
/-- Proposition 1(ii) in the setting of §5 (p. 24, with p. 12): joint convexity of the generalized
relative entropy, `I((1 − λ)ℙ′₁ + λℙ′₂, (1 − λ)ℙ₁ + λℙ₂) ≤ (1 − λ) I(ℙ′₁, ℙ₁) + λ I(ℙ′₂, ℙ₂)` for
λ ∈ [0, 1] (the variable `t` below). -/
theorem solution {d : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin d))} (hΞ : IsCompact Ξ)
    (ℙ'₁ ℙ₁ ℙ'₂ ℙ₂ : DROOptimal.Continuous.Dist Ξ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InformationTheory.klDiv
        (ENNReal.ofReal (1 - t) • (ℙ'₁ : Measure ↥Ξ) + ENNReal.ofReal t • (ℙ'₂ : Measure ↥Ξ))
        (ENNReal.ofReal (1 - t) • (ℙ₁ : Measure ↥Ξ) + ENNReal.ofReal t • (ℙ₂ : Measure ↥Ξ)) ≤
      ENNReal.ofReal (1 - t) * relEnt ℙ'₁ ℙ₁ + ENNReal.ofReal t * relEnt ℙ'₂ ℙ₂ := by
  have := mix_le (1 - t).toNNReal t.toNNReal (ℙ'₁ : Measure ↥Ξ) (ℙ₁ : Measure ↥Ξ)
    (ℙ'₂ : Measure ↥Ξ) (ℙ₂ : Measure ↥Ξ)
  simpa [DROOptimal.Continuous.relEnt, ENNReal.ofReal] using this

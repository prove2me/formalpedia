-- Prove2me | solution 1 for DROOptimal.Continuous.proposition_1_ii_general
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:50.990674+00:00
-- url     : https://prove2.me/submissions/d768f215-1789-4409-a36f-8392a78c1c42

import Mathlib
import Definitions.hex_c1.hex_5d.Def_DROOptimal_Continuous_Setting

open MeasureTheory InformationTheory
open DROOptimal.Continuous (relEnt)
open scoped ENNReal

private theorem klDiv_add_le {α : Type*} [MeasurableSpace α]
    (μ₁ ν₁ μ₂ ν₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    klDiv (μ₁ + μ₂) (ν₁ + ν₂) ≤ klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  by_cases h₁ : μ₁ ≪ ν₁
  swap; · simp [klDiv_of_not_ac h₁]
  by_cases h₂ : μ₂ ≪ ν₂
  swap; · simp [klDiv_of_not_ac h₂]
  let tag (μ ν : Measure α) : Measure (α ⊕ α) := μ.map Sum.inl + ν.map Sum.inr
  let p : α ⊕ α → α := Sum.elim id id
  have hp : Measurable p := measurable_id.sumElim measurable_id
  have forget (μ ν : Measure α) : (tag μ ν).map p = μ + ν := by
    unfold tag
    rw [Measure.map_add _ _ hp, Measure.map_map hp measurable_inl,
      Measure.map_map hp measurable_inr]
    change μ.map id + ν.map id = _
    rw [Measure.map_id, Measure.map_id]
  rw [← forget μ₁ μ₂, ← forget ν₁ ν₂]
  refine (klDiv_map_le _ _ hp).trans (le_of_eq ?_)
  let f := Sum.elim (μ₁.rnDeriv ν₁) (μ₂.rnDeriv ν₂)
  have hf : Measurable f :=
    (Measure.measurable_rnDeriv _ _).sumElim (Measure.measurable_rnDeriv _ _)
  have hd : (tag ν₁ ν₂).withDensity f = tag μ₁ μ₂ := by
    unfold tag
    rw [withDensity_add_measure]
    ext s hs
    rw [Measure.add_apply, Measure.add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_map hs hf measurable_inl, setLIntegral_map hs hf measurable_inr,
      Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs]
    exact congrArg₂ (· + ·) (Measure.setLIntegral_rnDeriv h₁ _) (Measure.setLIntegral_rnDeriv h₂ _)
  have hder : (tag μ₁ μ₂).rnDeriv (tag ν₁ ν₂) =ᵐ[tag ν₁ ν₂] f := by
    rw [← hd]
    exact Measure.rnDeriv_withDensity _ hf
  have hac : tag μ₁ μ₂ ≪ tag ν₁ ν₂ := (h₁.map measurable_inl).add (h₂.map measurable_inr)
  rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac h₁,
    klDiv_eq_lintegral_klFun_of_ac h₂]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂tag ν₁ ν₂ := by
      apply lintegral_congr_ae
      filter_upwards [hder] with x hx using by rw [hx]
    _ = _ := by
      have hm : Measurable (fun x ↦ ENNReal.ofReal (klFun (f x).toReal)) := by fun_prop
      unfold tag
      rw [lintegral_add_measure, lintegral_map hm measurable_inl, lintegral_map hm measurable_inr]
      rfl

theorem solution {d : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin d))} (hΞ : IsCompact Ξ)
    (ℙ'₁ ℙ₁ ℙ'₂ ℙ₂ : DROOptimal.Continuous.Dist Ξ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InformationTheory.klDiv
        (ENNReal.ofReal (1 - t) • (ℙ'₁ : Measure ↥Ξ) + ENNReal.ofReal t • (ℙ'₂ : Measure ↥Ξ))
        (ENNReal.ofReal (1 - t) • (ℙ₁ : Measure ↥Ξ) + ENNReal.ofReal t • (ℙ₂ : Measure ↥Ξ)) ≤
      ENNReal.ofReal (1 - t) * relEnt ℙ'₁ ℙ₁ + ENNReal.ofReal t * relEnt ℙ'₂ ℙ₂ := by
  have h := klDiv_add_le
    ((1 - t).toNNReal • (ℙ'₁ : Measure ↥Ξ)) ((1 - t).toNNReal • (ℙ₁ : Measure ↥Ξ))
    (t.toNNReal • (ℙ'₂ : Measure ↥Ξ)) (t.toNNReal • (ℙ₂ : Measure ↥Ξ))
  rw [klDiv_smul_same, klDiv_smul_same] at h
  exact h

-- Prove2me | solution 1 for PersuasionStopping.theorem_1_v2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:18:49.633487+00:00
-- url     : https://prove2.me/submissions/d7b2949e-599b-4359-954f-d9b98342bb73

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

open PersuasionStopping

private noncomputable def prior : Fin 3 → ℝ := ![1/2, 1/2, 0]

private noncomputable def exampleM : Model (Fin 3) where
  Tbar := 1
  μ0 := prior
  U := fun μ _ => |μ 0 - 1/2|
  V := fun μ _ => √(μ 2)

private lemma prior_mem : prior ∈ stdSimplex ℝ (Fin 3) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [prior]
  · rw [Fin.sum_univ_three]
    change (1:ℝ)/2 + 1/2 + 0 = 1
    norm_num

private lemma regular : exampleM.Standing := by
  refine ⟨zero_lt_one, prior_mem, ⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h : p.1 0 ≤ 1 := stdSimplex.le_one ⟨p.1, hp.1⟩ 0
    have h' := hp.1.1 0
    change |(|p.1 0 - 1/2|)| ≤ 1
    rw [abs_abs, abs_le]
    constructor <;> linarith
  · intro p hp
    change |√(p.1 2)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact stdSimplex.le_one ⟨p.1, hp.1⟩ 2
  · change Measurable (fun p : (Fin 3 → ℝ) × ℝ => |p.1 0 - 1/2|)
    fun_prop
  · change Measurable (fun p : (Fin 3 → ℝ) × ℝ => √(p.1 2))
    fun_prop
  · intro t _
    refine ⟨convex_stdSimplex _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    change |a * x 0 + b * y 0 - 1/2| ≤ a * |x 0 - 1/2| + b * |y 0 - 1/2|
    rw [show a * x 0 + b * y 0 - 1/2 = a * (x 0 - 1/2) + b * (y 0 - 1/2) by linarith]
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * (x 0 - 1/2)) (b * (y 0 - 1/2))
  · exact fun _ _ _ _ _ _ _ => le_rfl

private lemma immediate : exampleM.SolvesR (Measure.dirac (prior, 0)) := by
  have hp : (prior, (0 : ℝ)) ∈ exampleM.D := ⟨prior_mem, le_rfl, zero_le_one⟩
  refine ⟨⟨⟨inferInstance, by simp [Measure.dirac_apply, hp], fun i => by simp [exampleM]⟩, ?_⟩, ?_⟩
  · intro t ht
    have hn : (prior, (0 : ℝ)) ∉ {p : (Fin 3 → ℝ) × ℝ | t < p.2} := not_lt.mpr ht.1
    simp [Model.slack, Model.contValue, Model.Uhom, contBelief, hn]
  · intro g hg
    have : IsProbabilityMeasure g := hg.1.1
    have hd : ∀ᵐ p ∂g, p ∈ exampleM.D := ae_iff.mpr hg.1.2.1
    have hi : Integrable (fun p => p.1 2) g := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hd] with p hp'
      rw [Real.norm_eq_abs, abs_of_nonneg (hp'.1.1 2)]
      exact stdSimplex.le_one ⟨p.1, hp'.1⟩ 2
    have hz : (fun p => p.1 2) =ᵐ[g] (0 : ((Fin 3 → ℝ) × ℝ) → ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae (hd.mono fun _ h => h.1.1 2) hi).mp (hg.1.2.2 2)
    have he : (fun p => exampleM.V p.1 p.2) =ᵐ[g] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with p h
      change p.1 2 = 0 at h
      simp [exampleM, h]
    rw [integral_congr_ae he]
    simp [exampleM, prior]

theorem solution : ¬ (∀ {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (hLip : ∃ K : ℝ, ∀ t ∈ M.T, ∀ μ ∈ stdSimplex ℝ Θ, ∀ ν ∈ stdSimplex ℝ Θ,
      |M.U μ t - M.U ν t| ≤ K * ∑ θ, |μ θ - ν θ|),
    (∀ (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ),
      M.InDeltaMu0 f → M.IsMultiplier Λ → M.IsSelection f Λ γ → M.FOC f Λ γ a → M.OCC f →
        M.ComplSlack f Λ → M.SolvesR f) ∧
    (M.Assumption1 → M.Assumption2 → ∀ f : Measure ((Θ → ℝ) × ℝ), M.SolvesR f →
      ∃ Λ : Measure ℝ, M.DualOptD Λ ∧
        ∃ (a : Θ → ℝ) (γ : ℝ → Θ → ℝ), M.IsSelection f Λ γ ∧ M.FOC f Λ γ a)) := by
  intro claim
  have hLip : ∃ K : ℝ, ∀ t ∈ exampleM.T, ∀ μ ∈ stdSimplex ℝ (Fin 3), ∀ ν ∈ stdSimplex ℝ (Fin 3),
      |exampleM.U μ t - exampleM.U ν t| ≤ K * ∑ θ, |μ θ - ν θ| := by
    refine ⟨1, fun t _ μ _ ν _ => ?_⟩
    rw [one_mul]
    apply (abs_abs_sub_abs_le_abs_sub (μ 0 - 1/2) (ν 0 - 1/2)).trans
    rw [sub_sub_sub_cancel_right]
    exact Finset.single_le_sum (f := fun i => |μ i - ν i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
  have h1 : exampleM.Assumption1 := by
    intro t _
    norm_num [exampleM, Fin.sum_univ_three, Pi.single_apply, show prior 2 = 0 from rfl,
      show prior 0 = 1/2 from rfl, show prior 1 = 1/2 from rfl]
  have h2 : exampleM.Assumption2 := by
    have hu : Continuous (fun p : (Fin 3 → ℝ) × ℝ => |p.1 0 - 1/2|) := by fun_prop
    have hv : Continuous (fun p : (Fin 3 → ℝ) × ℝ => √(p.1 2)) := by fun_prop
    refine ⟨hu.continuousOn, hv.continuousOn.upperSemicontinuousOn, ?_⟩
    intro x _ S hS
    exact Eventually.of_forall fun _ _ => refl_mem_uniformity hS
  obtain ⟨Λ, hΛ, a, γ, _, hfo⟩ := (claim exampleM regular hLip).2 h1 h2 _ immediate
  have hsub : Iio (0 : ℝ) ⊆ exampleM.Tintᶜ := fun _ ht h => not_lt.mpr h.1 ht
  have hz : Λ (Iio 0) = 0 := measure_mono_null hsub hΛ.1.2
  have hell (μ : Fin 3 → ℝ) : exampleM.ell Λ γ μ 0 = √(μ 2) := by
    simp [Model.ell, cdf, Measure.real, Measure.restrict_eq_zero.mpr hz, hz, exampleM]
  have hs : InSupport (Measure.dirac (prior, (0 : ℝ))) (prior, 0) := by
    intro s h
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds h)]
    exact zero_lt_one
  have he := hfo.2 _ hs
  change exampleM.ell Λ γ prior 0 = a ⬝ᵥ prior at he
  rw [hell] at he
  simp only [dotProduct, Fin.sum_univ_three, show prior 0 = 1/2 from rfl,
    show prior 1 = 1/2 from rfl, show prior 2 = 0 from rfl, Real.sqrt_zero, mul_zero, add_zero] at he
  let c := a 2 - a 1
  let s := (|c| + 2)⁻¹
  have hs0 : 0 < s := by unfold s; positivity
  have hprod : (|c| + 2) * s = 1 := mul_inv_cancel₀ (by positivity)
  have hsmall : s ≤ 1/2 := by nlinarith [mul_nonneg (abs_nonneg c) hs0.le]
  have hcs : c * s < 1 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) hs0.le]
  let μ : Fin 3 → ℝ := ![1/2, 1/2 - s^2, s^2]
  have hm : μ ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [μ] <;> nlinarith
    · rw [Fin.sum_univ_three]
      change 1/2 + (1/2 - s^2) + s^2 = 1
      ring
  have hi : exampleM.ell Λ γ μ 0 ≤ a ⬝ᵥ μ := hfo.1 (μ, 0) ⟨hm, le_rfl, zero_le_one⟩
  rw [hell] at hi
  simp only [dotProduct, Fin.sum_univ_three, show μ 0 = 1/2 from rfl,
    show μ 1 = 1/2 - s^2 from rfl, show μ 2 = s^2 from rfl, Real.sqrt_sq hs0.le] at hi
  have hlt := mul_lt_mul_of_pos_right hcs hs0
  unfold c at hlt
  linarith

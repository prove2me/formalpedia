-- Prove2me | solution 1 for Noba2018.Periodic.levyExponentSplitAtMinusOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:03:53.238205+00:00
-- url     : https://prove2.me/submissions/3adc8a4b-c4fe-4e3b-b175-eda980b27c8a

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Theorems.hex_27.hex_ba.Thm_AvramDividend_Classical_exp_compensated_jump_min_sq_bound

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Split the genuine generator truncation into square-integrable small
negative jumps and a finite large-jump measure. Gaussian and drift terms are
kept unchanged; no variation or complete-monotonicity hypothesis is needed. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    let S := Ioo (-1 : ℝ) 0
    let B := Iic (-1 : ℝ)
    IsFiniteMeasure (L.ν.restrict B) ∧ IntegrableOn (fun z : ℝ => z^2) S L.ν ∧
    ∀ s ≥ 0, L.ψ s = L.c*s+(L.σ^2/2)*s^2+
      (∫ z in S, Real.exp (s*z)-1-s*z ∂L.ν)+∫ z in B, Real.exp (s*z)-1 ∂L.ν := by
  dsimp only
  let S := Ioo (-1 : ℝ) 0
  let B := Iic (-1 : ℝ)
  let M (z : ℝ) := min 1 (z^2)
  have heS : ∀ z ∈ S, M z = z^2 := by
    intro z hz
    unfold M
    have hz' : -1 < z ∧ z < 0 := hz
    have H : 0 ≤ (z+1)*(1-z) := mul_nonneg (by linarith [hz'.1]) (by linarith [hz'.2])
    have h' : z^2 ≤ 1 := by nlinarith [H]
    exact min_eq_right h'
  have heB : ∀ z ∈ B, M z = 1 := by
    intro z hz
    unfold M
    have hz' : z ≤ (-1 : ℝ) := hz
    have H : 0 ≤ (-(z+1))*(1-z) := mul_nonneg (by linarith) (by linarith)
    have h' : 1 ≤ z^2 := by nlinarith [H]
    exact min_eq_left h'
  have hM : Integrable M L.ν := by
    refine ⟨(by unfold M; fun_prop : Continuous M).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by unfold M; positivity)).2
      L.ν_integrable
  have hS : IntegrableOn (fun z : ℝ => z^2) S L.ν :=
    hM.integrableOn.congr_fun heS measurableSet_Ioo
  have hB : IsFiniteMeasure (L.ν.restrict B) := by
    have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) B L.ν :=
      hM.integrableOn.congr_fun heB measurableSet_Iic
    exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp hI
  refine ⟨hB,hS,?_⟩
  intro s hs
  let J (z : ℝ) := Real.exp (s*z)-1-s*z*(Ioo (-1 : ℝ) 1).indicator 1 z
  have hD (z : ℝ) (hz : z ∈ S) : J z = Real.exp (s*z)-1-s*z := by
    have hh : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
    simp [J,indicator_of_mem hh]
  have hI (z : ℝ) (hz : z ∈ B) : J z = Real.exp (s*z)-1 := by
    have hh : z ∉ Ioo (-1 : ℝ) 1 := fun h => (not_lt_of_ge hz) h.1
    simp [J,indicator_of_notMem hh]
  obtain ⟨A,hA,hAB⟩ := exp_compensated_jump_min_sq_bound s hs
  have hJ : IntegrableOn J (Iio (0 : ℝ)) L.ν := by
    have hMi : Measurable ((Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioo
    have hJm : Measurable J := by unfold J; fun_prop
    refine (hM.integrableOn.const_mul A).mono' hJm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio (a := (0 : ℝ)))] with z hz
    exact hAB z hz
  have hUN : S ∪ B = Iio (0 : ℝ) := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.2
      · exact lt_of_le_of_lt (show z ≤ (-1 : ℝ) from hz) (by norm_num)
    · intro hz
      rcases le_or_gt z (-1 : ℝ) with h | h
      · exact Or.inr h
      · exact Or.inl ⟨h,hz⟩
  have hdis : Disjoint S B := disjoint_left.2 fun z hz₁ hz₂ => (not_lt_of_ge hz₂) hz₁.1
  have hSL : S ⊆ Iio (0 : ℝ) := fun _ hz => hz.2
  have hBL : B ⊆ Iio (0 : ℝ) := fun z hz =>
    lt_of_le_of_lt (show z ≤ (-1 : ℝ) from hz) (by norm_num)
  have H := setIntegral_union hdis (measurableSet_Iic (a:=(-1:ℝ)))
    (hJ.mono_set hSL) (hJ.mono_set hBL)
  rw [hUN] at H
  have HL : (∫ z in S,J z ∂L.ν) = ∫ z in S,Real.exp (s*z)-1-s*z ∂L.ν :=
    setIntegral_congr_fun measurableSet_Ioo hD
  have HR : (∫ z in B,J z ∂L.ν) = ∫ z in B,Real.exp (s*z)-1 ∂L.ν :=
    setIntegral_congr_fun measurableSet_Iic hI
  unfold SpectrallyNegativeLevy.ψ laplaceExponent
  change L.c*s+L.σ^2*s^2/2+(∫ z in Iio (0 : ℝ), J z ∂L.ν) = _
  rw [H,HL,HR]
  ring

#print axioms solution

-- Prove2me | solution 1 for Kyprianou.Ch06.finiteIntensityCompoundPoissonSupportedCharacterLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:43:10.476244+00:00
-- url     : https://prove2.me/submissions/d6b5c71b-47ac-455e-a823-b4891541aa3d

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory
open scoped BigOperators ENNReal
set_option autoImplicit false

/-- A finite intensity on a measurable additive commutative monoid produces
a compound Poisson probability law for every bounded multiplicative character. -/
theorem solution {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (Λ : Measure E) [IsFiniteMeasure Λ]
    (H : Set E) (hH : MeasurableSet H) (hzero : (0 : E) ∈ H)
    (haddH : ∀ x y, x ∈ H → y ∈ H → x+y ∈ H)
    (hΛH : ∀ᵐ x ∂Λ, x ∈ H) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ H) ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂ν) = Complex.exp (∫ x, (f x - 1) ∂Λ) := by
  let a : Real := (Λ Set.univ).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hΛ : Λ Set.univ = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal (measure_ne_top Λ _)).symm
  let sumMap (k : Nat) (x : Fin k → E) : E := ∑ i, x i
  have hsum (k : Nat) : Measurable (sumMap k) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  let weight (k : Nat) : Real := Real.exp (-a) / (k.factorial : Real)
  have hw (k : Nat) : 0 ≤ weight k := by dsimp [weight]; positivity
  let C (k : Nat) : Measure E := ENNReal.ofReal (weight k) •
    Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)
  let ν := Measure.sum C
  have hmass (k : Nat) : C k Set.univ =
      ENNReal.ofReal (Real.exp (-a) * (a^k / (k.factorial : Real))) := by
    change (ENNReal.ofReal (weight k) •
      Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)) Set.univ = _
    rw [Measure.smul_apply, Measure.map_apply (hsum k) MeasurableSet.univ]
    simp only [Set.preimage_univ, Measure.pi_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hΛ, smul_eq_mul]
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (hw k)]
    congr 1
    dsimp [weight]
    ring
  have hseries : HasSum (fun k : Nat => Real.exp (-a) *
      (a^k / (k.factorial : Real))) 1 := by
    have hh := (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-a))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    exact hh
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change (Measure.sum C) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hmass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hseries.summable,
      hseries.tsum_eq, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := hprob
  have hmassH : Λ H = Λ Set.univ := by
    have hn : Λ Hᶜ = 0 := ae_iff.mp hΛH
    have hh := measure_add_measure_compl (μ := Λ) hH
    rw [hn,add_zero] at hh
    exact hh
  have hC (k : Nat) : C k Hᶜ = 0 := by
    have hs : MeasurableSet (Set.pi Set.univ (fun _ : Fin k => H)) :=
      MeasurableSet.pi (Set.to_countable _) (fun _ _ => hH)
    have hmass' : (Measure.pi fun _ : Fin k => Λ) (Set.pi Set.univ (fun _ : Fin k => H)) =
        (Measure.pi fun _ : Fin k => Λ) Set.univ := by
      rw [Measure.pi_pi,Measure.pi_univ]
      simp_rw [hmassH]
    have hnull : (Measure.pi fun _ : Fin k => Λ) (Set.pi Set.univ (fun _ : Fin k => H))ᶜ = 0 := by
      rw [measure_compl hs (measure_ne_top _ _),hmass',tsub_self]
    change (ENNReal.ofReal (weight k) • Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)) Hᶜ = 0
    rw [Measure.smul_apply,Measure.map_apply (hsum k) hH.compl]
    have hh : (Measure.pi fun _ : Fin k => Λ) ((sumMap k) ⁻¹' Hᶜ) = 0 := by
      apply measure_mono_null _ hnull
      intro x hx hx'
      apply hx
      change sumMap k x ∈ H
      dsimp [sumMap]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simpa using hzero
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi]
        exact haddH _ _ (hx' i (Set.mem_univ i)) ih
    rw [hh,smul_zero]
  have hνH : ∀ᵐ x ∂ν, x ∈ H := by
    apply ae_iff.mpr
    change (Measure.sum C) Hᶜ = 0
    rw [Measure.sum_apply _ hH.compl]
    simp_rw [hC]
    simp
  refine ⟨ν, hprob, hνH, ?_⟩
  intro f hf hb h0 hadd
  have mapSum (k : Nat) (x : Fin k → E) : f (sumMap k x) = ∏ i, f (x i) := by
    dsimp [sumMap]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hadd, ih]
  have hfν : Integrable f ν := (integrable_const (1 : Real)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hfΛ : Integrable f Λ := (integrable_const (1 : Real)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  let z : Complex := ∫ x, f x ∂Λ
  have hterm (k : Nat) : (∫ x, f x ∂C k) =
      Complex.exp (-(a : Complex)) * (z^k / (k.factorial : Complex)) := by
    change (∫ x, f x ∂(ENNReal.ofReal (weight k) •
      Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ))) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw k),
      integral_map (hsum k).aemeasurable hf.aestronglyMeasurable]
    simp_rw [mapSum]
    rw [integral_fintype_prod_eq_pow]
    simp only [Fintype.card_fin, z, weight, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hz : (∫ x, (f x - 1) ∂Λ) = z - (a : Complex) := by
    rw [integral_sub hfΛ (integrable_const _), integral_const]
    simp [z,a,measureReal_def,Complex.real_smul]
  change (∫ x, f x ∂Measure.sum C) = _
  rw [integral_sum_measure hfν]
  simp_rw [hterm]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, hz]
  congr 1
  ring

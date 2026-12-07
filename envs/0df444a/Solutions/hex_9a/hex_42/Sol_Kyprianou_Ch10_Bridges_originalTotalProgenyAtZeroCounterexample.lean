-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:40:29.710874+00:00
-- url     : https://prove2.me/submissions/82b123db-7f1b-439b-8e64-44ae6036d2a3

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extinction discountedUntil progenyUntil extendedProgenyLaplace)

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_eq (θ : Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem identified : HasIdentifiedMechanism decline mechanism := by
  let u : ℝ → Time → ℝ := fun t θ => (θ : ℝ) * Real.exp (-t)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · simp [u]
  · intro t ht θ
    have hp : 0 ≤ u t θ := by dsimp [u]; positivity
    refine ⟨hp, ?_⟩
    rw [psi_eq, Real.coe_toNNReal _ hp]
    have h := (((hasDerivAt_id t).neg).exp.const_mul (θ : ℝ)).hasDerivWithinAt (s := Ici 0)
    simpa [u, Pi.neg_apply, mul_neg] using h
  · intro x t θ
    unfold laplace
    change (∫⁻ w, expNegMass θ (decline.process t w) ∂ Measure.dirac x) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass)
    rw [lintegral_dirac]
    have hp : 0 ≤ u (t : ℝ) θ := by dsimp [u]; positivity
    have hfin : decline.process t x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simp only [expNegMass, hfin, ENNReal.coe_ne_top, if_false]
    simp only [decline, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ hp]
    congr 2
    simp [u]
    ring

private noncomputable def ν := expMeasure (1 : ℝ)

private theorem eProb : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure zero_lt_one

private theorem eAtom (a : ℝ) : ν {a} = 0 := by
  rw [ν, expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
  simp

private noncomputable def insertPositiveRandomZero {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) : CSBPRaw (Ω × ℝ) where
  process t p := if Real.exp p.2 = (t : ℝ) then 0 else Y.process t p.1
  law x := (Y.law x).prod ν
  probability x := by
    letI := eProb
    letI := Y.probability x
    infer_instance
  measurable_coordinate t :=
    Measurable.ite (measurableSet_eq_fun (Real.continuous_exp.measurable.comp measurable_snd) measurable_const)
      measurable_const ((Y.measurable_coordinate t).comp measurable_fst)
  starts_at x := by
    letI := eProb
    have h : {p : Ω × ℝ | (if Real.exp p.2 = ((0 : Time) : ℝ)
        then (0 : Mass) else Y.process 0 p.1) = (x : Mass)} =
        ({w | Y.process 0 w = (x : Mass)} ×ˢ (univ : Set ℝ)) := by
      ext p
      simp [(Real.exp_pos p.2).ne']
    change (Y.law x).prod ν _ = 1
    rw [h,Measure.prod_prod,Y.starts_at,measure_univ,one_mul]

private theorem modLaplace {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (x t θ : Time) : laplace (insertPositiveRandomZero Y) x t θ = laplace Y x t θ := by
  letI := eProb
  letI := Y.probability x
  let μ := (Y.law x).prod ν
  have hn : ∀ᵐ p ∂μ, Real.exp p.2 ≠ (t : ℝ) := by
    by_cases he : ∃ r : ℝ, Real.exp r = (t : ℝ)
    · obtain ⟨r,hr⟩ := he
      rw [← hr,ae_iff]
      have he' : {p : Ω × ℝ | ¬ Real.exp p.2 ≠ Real.exp r} = (univ : Set Ω) ×ˢ {r} := by
        ext p
        simp [Real.exp_eq_exp]
      rw [he',show μ = (Y.law x).prod ν from rfl,Measure.prod_prod,eAtom,mul_zero]
    · exact Eventually.of_forall fun p hp => he ⟨p.2,hp⟩
  let f := fun p : Ω × ℝ => expNegMass θ (Y.process t p.1)
  have hE : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hf : Measurable f := hE.comp ((Y.measurable_coordinate t).comp measurable_fst)
  unfold laplace
  calc
    _ = ∫⁻ p, f p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hn] with p hp
      simp [insertPositiveRandomZero,f,hp]
    _ = _ := by
      rw [show μ = (Y.law x).prod ν from rfl, lintegral_prod _ hf.aemeasurable]
      simp [f]

private theorem finiteStopInfiniteProgeny {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (w : Ω) (stop : Mass) (hs : stop ≠ ⊤) (h0 : Y.process 0 w = 1) :
    progenyUntil Y w stop = ⊤ := by
  unfold progenyUntil
  rw [if_neg hs]
  apply top_unique
  calc
    ⊤ = (volume : Measure ℝ) (Iio 0) := by simp
    _ = ∫⁻ (_ : ℝ) in Iio 0, (1 : Mass) ∂volume := by simp
    _ = ∫⁻ s in Iio 0, Y.process (Real.toNNReal s) w ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s h
      have hneg : s < 0 := h
      rw [Real.toNNReal_of_nonpos hneg.le,h0]
    _ ≤ _ := lintegral_mono_set (Iio_subset_Iio ENNReal.toReal_nonneg)

theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by
  classical
  intro H
  let V := insertPositiveRandomZero decline
  obtain ⟨u,hu,hL⟩ := identified
  have hind : HasIdentifiedMechanism V mechanism :=
    ⟨u,hu,fun x t θ => (modLaplace decline x t θ).trans (hL x t θ)⟩
  have grow : MechanismGrows mechanism := by
    unfold MechanismGrows
    simp only [psi_eq]
    exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := H (Time × ℝ) inferInstance V mechanism hind rfl grow 1 0 zero_lt_one
  let P := V.law 1
  letI : IsProbabilityMeasure P := V.probability 1
  have hstart : ∀ᵐ w ∂P, V.process 0 w = 1 := by
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (V.measurable_coordinate 0) measurable_const)).mpr
    simpa [P] using V.starts_at 1
  have hs (w : Time × ℝ) : extinction V w ≠ ⊤ := by
    let t := Real.toNNReal (Real.exp w.2)
    have ht : 0 < t := Real.toNNReal_pos.mpr (Real.exp_pos _)
    have hV : V.process t w = 0 := by
      simp [V,insertPositiveRandomZero,t,Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hh : extinction V w ≤ (t : Mass) := sInf_le
      ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr ht,by simpa using hV⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh
  have hzero : (∫⁻ w, discountedUntil V 0 w (extinction V w) ∂P) = 0 := by
    rw [← lintegral_zero (μ := P)]
    apply lintegral_congr_ae
    filter_upwards [hstart] with w hw
    simp [discountedUntil, finiteStopInfiniteProgeny V w _ (hs w) hw,
      extendedProgenyLaplace]
  change (∫⁻ w, discountedUntil V 0 w (extinction V w) ∂P) = _ at h
  rw [hzero,Progeny.rightInverse_zero] at h
  have hroot : Progeny.rightmostRoot (Mechanism.psi mechanism) = 0 := by
    unfold Progeny.rightmostRoot
    simp only [psi_eq,NNReal.coe_eq_zero]
    have he : {q : Time | q = 0} = {0} := rfl
    rw [he,Set.image_singleton,ENNReal.coe_zero,sSup_singleton]
  simp [hroot,Immigration.expNegExtended] at h

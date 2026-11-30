-- Prove2me | solution 1 for Kyprianou.Ch06.vectorExponentialClockConvolutionRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:49:19.610147+00:00
-- url     : https://prove2.me/submissions/eb5d2c96-7753-44f2-8164-e3ef69e135bb

import Definitions.hex_85.hex_3c.Def_Kyprianou_Ch06_TimePositionCharFun
import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_69.hex_1d.Thm_Kyprianou_Ch06_jointClockEvaluationMeasurableVersion
import Theorems.hex_34.hex_6c.Thm_Kyprianou_Ch06_measurableRightGridApproximation
import Theorems.hex_6c.hex_62.Thm_Kyprianou_Ch06_vectorExponentialClockRationalTransform
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
/-- Real gamma moment-generating function throughout its open half-line of convergence. -/
private theorem localGammaReal (a p : Real) (ha : 0 < a) (hp : 0 < p) (r : Real) (hr : r < p) :
    Integrable (fun x : Real => Real.exp (r*x)) (gammaMeasure a p) ∧
    mgf id (gammaMeasure a p) r = (p/(p-r)) ^ a := by
  have hpr : 0 < p-r := sub_pos.mpr hr
  have hcoef : 0 < (p/(p-r)) ^ a := Real.rpow_pos_of_pos (div_pos hp hpr) _
  let c := (p/(p-r)) ^ a
  have hpdf (x : Real) :
      gammaPDFReal a p x * Real.exp (r*x) = c * gammaPDFReal a (p-r) x := by
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal, if_pos hx, c, Real.div_rpow hp.le hpr.le]
      rw [mul_assoc, mul_assoc, ← Real.exp_add]
      have he : -(p*x)+r*x = -((p-r)*x) := by ring
      rw [he]
      field_simp [Real.rpow_pos_of_pos hpr a |>.ne', Real.Gamma_pos_of_pos ha |>.ne']
    · simp [gammaPDFReal,hx]
  have hpdfint (b : Real) (hb : 0 < b) : (∫ x, gammaPDFReal a b x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (gammaPDFReal_nonneg ha hb)) (by fun_prop)]
    change (∫⁻ x, gammaPDF a b x).toReal = 1
    rw [lintegral_gammaPDF_eq_one ha hb, ENNReal.toReal_one]
  have heq : mgf id (gammaMeasure a p) r = c := by
    unfold mgf gammaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF a p) from (measurable_gammaPDFReal a p).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) ]
    simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hp _),
      smul_eq_mul, id_eq]
    simp_rw [hpdf]
    rw [integral_const_mul,hpdfint (p-r) hpr,mul_one]
  refine ⟨?_, heq⟩
  by_contra hn
  have hz : mgf id (gammaMeasure a p) r = 0 := mgf_undef hn
  exact hcoef.ne' (heq.symm.trans hz)
/-- Complex gamma moment generating function on the full domain of convergence. -/
private theorem localGammaComplex (a p : Real) (ha : 0 < a) (hp : 0 < p) (z : Complex) (hz : z.re < p) :
    complexMGF id (gammaMeasure a p) z = ((p : Complex) / ((p : Complex)-z)) ^ (a : Complex) := by
  let U : Set Complex := {z | z.re < p}
  let g : Complex → Complex := fun z => ((p : Complex) / ((p : Complex)-z)) ^ (a : Complex)
  have hU : IsOpen U := isOpen_Iio.preimage Complex.continuous_re
  have hpre : IsPreconnected U := (convex_Iio p).linear_preimage Complex.reLm |>.isPreconnected
  have hsubset : Set.Iio p ⊆ interior (integrableExpSet id (gammaMeasure a p)) :=
    interior_maximal (fun r hr => (localGammaReal a p ha hp r hr).1) isOpen_Iio
  have hF : AnalyticOnNhd Complex (complexMGF id (gammaMeasure a p)) U :=
    analyticOnNhd_complexMGF.mono (fun z hz => hsubset hz)
  have hden (z : Complex) (hz : z ∈ U) : (p : Complex)-z ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact (ne_of_gt (sub_pos.mpr (show z.re < p from hz))) h
  have hslit (z : Complex) (hz : z ∈ U) :
      (p : Complex) / ((p : Complex)-z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
      Complex.sub_re]
    exact div_pos (mul_pos hp (sub_pos.mpr hz)) (Complex.normSq_pos.mpr (hden z hz))
  have hg : AnalyticOnNhd Complex g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    apply DifferentiableOn.cpow_const
    · exact DifferentiableOn.div (differentiableOn_const (p : Complex)) (DifferentiableOn.sub (differentiableOn_const (p : Complex)) differentiableOn_id) hden
    · exact hslit
  have hreal (r : Real) (hr : r < p) :
      complexMGF id (gammaMeasure a p) (r : Complex) = g (r : Complex) := by
    rw [complexMGF_ofReal, (localGammaReal a p ha hp r hr).2]
    dsimp [g]
    rw [Complex.ofReal_cpow (div_nonneg hp.le (sub_nonneg.mpr hr.le))]
    push_cast
    rfl
  have hfreq : ∃ᶠ z : Complex in 𝓝[≠] 0,
      complexMGF id (gammaMeasure a p) z = g z := by
    rw [frequently_iff_seq_forall]
    let r : Nat → Real := fun n => -(1 / ((n : Real)+1))
    have hr (n : Nat) : r n < 0 := by dsimp [r]; exact neg_neg_of_pos (by positivity)
    have hlim : Tendsto r atTop (𝓝 0) := by
      have h : Tendsto (fun n : Nat => (1 : Real) / ((n : Real)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [r, neg_zero] using h.neg
    refine ⟨fun n => (r n : Complex), ?_, fun n => hreal (r n) (lt_trans (hr n) hp)⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hlim, ?_⟩
    exact Eventually.of_forall fun n => by
      simpa using (hr n).ne
  have heq := hF.eqOn_of_preconnected_of_frequently_eq hg hpre
    (z₀ := (0 : Complex)) (by simpa [U] using hp) hfreq
  exact heq hz
/-- The gamma law is supported on nonnegative times, and clipping to NNReal
preserves every measurable integrand after coercion back to the reals. -/
private theorem localGammaClock (a p : Real) (ha : 0 < a) (hp : 0 < p) :
    let G := gammaMeasure a p
    let Q := G.map Real.toNNReal
    IsProbabilityMeasure Q ∧
    ∀ f : Real → Complex, Measurable f →
      (∫ t, f (t : Real) ∂Q) = ∫ t, f t ∂G := by
  dsimp only
  let G := gammaMeasure a p
  let _ : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure ha hp
  refine ⟨Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable, ?_⟩
  have hpos : ∀ᵐ t ∂G, 0 ≤ t := by
    rw [ae_iff]
    have he : {t : Real | ¬ 0 ≤ t} = Set.Iio 0 := by ext t; simp [not_le]
    rw [he]
    change gammaMeasure a p (Set.Iio 0) = 0
    rw [gammaMeasure, withDensity_apply _ (measurableSet_Iio : MeasurableSet (Set.Iio (0 : Real)))]
    rw [setLIntegral_congr_fun (g := fun _ => 0)
      (measurableSet_Iio : MeasurableSet (Set.Iio (0 : Real)))]
    · simp
    · intro t ht
      exact gammaPDF_of_neg ht
  intro f hf
  change (∫ t : NNReal, (f ∘ NNReal.toReal) t ∂G.map Real.toNNReal) = _
  rw [integral_map measurable_real_toNNReal.aemeasurable
    (hf.comp measurable_coe_nnreal_real).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hpos] with t ht
  simp [Real.coe_toNNReal t ht]
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat) (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → (Fin d → Real))
    (e : Omega → NNReal) (p : Real)
    (psi : (Fin d → Real) → Complex)
    (hp : 0 < p)
    (hX : IsVectorLevyProcess d P X)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent :
      ∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (Fin d → Real)) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | e omega ∈ B ∧
          (∀ i : Fin k, X (times i) omega ∈ A i)} =
          P {omega | e omega ∈ B} *
          P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Fin d → Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(∑ i : Fin d, theta i * X t omega i) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hJointMeas : Measurable
      (fun omega => (e omega, X (e omega) omega))) :
    let mu : Measure (NNReal × (Fin d → Real)) :=
      Measure.map (fun omega => (e omega, X (e omega) omega)) P
    (∀ n : Nat, 0 < n →
      ∃ nu : Measure (NNReal × (Fin d → Real)),
        IsProbabilityMeasure nu ∧
        ∀ (vartheta : Real) (theta : Fin d → Real),
          TimePositionCharFun d mu vartheta theta =
            (TimePositionCharFun d nu vartheta theta) ^ n) := by
  dsimp only
  intro n hn
  let a : Real := 1 / (n : Real)
  have ha : 0 < a := by dsimp [a]; positivity
  let G := gammaMeasure a p
  let Q : Measure NNReal := G.map Real.toNNReal
  have hQ := localGammaClock a p ha hp
  let _ : IsProbabilityMeasure Q := hQ.1
  obtain ⟨idx, grid, hi, _, hg⟩ := measurableRightGridApproximation
  have hRC : ∀ᵐ w ∂P, ∀ i t, ContinuousWithinAt
      (fun s => X s w i) (Set.Ici t) t := by
    filter_upwards [hX.2.2.2.2] with w hw
    exact fun i t => (hw i t).1
  obtain ⟨F, hF, hFeq⟩ := jointClockEvaluationMeasurableVersion P Q d X hX.1 hRC idx grid hi hg
  let H : NNReal × Omega → NNReal × (Fin d → Real) := fun z => (z.1,F z)
  have hH : Measurable H := measurable_fst.prodMk hF
  let nu := (Q.prod P).map H
  refine ⟨nu, Measure.isProbabilityMeasure_map hH.aemeasurable, ?_⟩
  intro vartheta theta
  let z : Complex := psi theta - Complex.I * (vartheta : Complex)
  have hz : 0 ≤ z.re := by
    have h := norm_integral_le_integral_norm (μ := P)
      (fun w => Complex.exp (Complex.I *
        (↑(∑ i : Fin d, theta i * X 1 w i) : Complex)))
    have hnorm (x : Real) : ‖Complex.exp (Complex.I * (x : Complex))‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    simp_rw [hnorm] at h
    have hOne : (∫ _w : Omega, (1 : Real) ∂P) = 1 := by simp
    rw [hOne] at h
    rw [hPsi 1 theta, Complex.norm_exp] at h
    have hh := Real.exp_le_one_iff.mp h
    simpa [z, Complex.sub_re, Complex.mul_re, Complex.mul_im] using hh
  let C : NNReal × (Fin d → Real) → Complex := fun x =>
    Complex.exp (Complex.I * (↑(vartheta * (x.1 : Real) +
      ∑ i : Fin d, theta i * x.2 i) : Complex))
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hbound (x : NNReal × (Fin d → Real)) : ‖C x‖ = 1 := by
    simp [C, Complex.norm_exp, Complex.mul_re]
  have hInt : Integrable (fun x => C (H x)) (Q.prod P) :=
    (integrable_const (1 : Real)).mono' (hC.measurable.comp hH).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [hbound])
  have hMarg (t : NNReal) : (∫ w, C (t, X t w) ∂P) = Complex.exp (-z * (t : Real)) := by
    calc
      _ = ∫ w, Complex.exp (Complex.I * (↑(vartheta * (t : Real)) : Complex)) *
          Complex.exp (Complex.I * (↑(∑ i : Fin d, theta i * X t w i) : Complex)) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with w
        dsimp [C]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = _ := by
        rw [integral_const_mul, hPsi, ← Complex.exp_add]
        congr 1
        push_cast
        dsimp [z]
        ring
  have hnu : TimePositionCharFun d nu vartheta theta =
      ((p : Complex) / ((p : Complex)+z)) ^ (a : Complex) := by
    unfold TimePositionCharFun
    change (∫ x, C x ∂(Q.prod P).map H) = _
    rw [integral_map hH.aemeasurable hC.measurable.aestronglyMeasurable, integral_prod _ hInt]
    have hinner : (∫ t, ∫ w, C (H (t,w)) ∂P ∂Q) =
        ∫ t, Complex.exp (-z * (t : Real)) ∂Q := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hFeq] with t ht
      rw [← hMarg t]
      apply integral_congr_ae
      filter_upwards [ht] with w hw
      simp only [H, hw]
    rw [hinner, hQ.2 (fun t => Complex.exp (-z * (t : Complex))) (by fun_prop)]
    have hmgf := localGammaComplex a p ha hp (-z) (by simp; linarith)
    change (∫ t, Complex.exp ((-z) * (t : Complex)) ∂G) = _ at hmgf
    simpa [sub_neg_eq_add] using hmgf
  rw [hnu, vectorExponentialClockRationalTransform d P X e p psi hp hX hExp hExpIndependent hPsi hJointMeas]
  have haeq : (a : Complex) = ((n : Complex)⁻¹) := by dsimp [a]; push_cast; simp
  rw [haeq, Complex.cpow_nat_inv_pow _ (Nat.ne_of_gt hn)]
  congr 1
  dsimp [z]
  ring

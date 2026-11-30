-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissiblePairFullDampedJumpRepresentationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:55:03.601908+00:00
-- url     : https://prove2.me/submissions/088a91a9-613a-4bbb-afd8-652e324dba8d

import Theorems.hex_18.hex_7c.Thm_Kyprianou_Ch06_Bridges_admissibleSignedConeRepresentationFullDampedV2
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open ProbabilityTheory
private theorem drift_zero_of_small_support
    (mu : Measure (NNReal × Real)) [IsProbabilityMeasure mu]
    (f : NNReal × Real → Real) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hsmall : ∀ e : Real, 0 < e → 0 < mu {z | f z < e})
    (d : Real) (hd : 0 ≤ d)
    (hL : ∀ s : Real, 0 ≤ s → (∫ z, Real.exp (-s*f z) ∂mu) ≤ Real.exp (-s*d)) :
    d = 0 := by
  by_contra hne
  have hd0 : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  let S : Set (NNReal × Real) := {z | f z < d/2}
  have hS : MeasurableSet S := measurableSet_lt hf measurable_const
  let c := mu.real S
  have hc : 0 < c := ENNReal.toReal_pos (ne_of_gt (hsmall (d/2) (by positivity)))
    (measure_ne_top _ _)
  let s := (|Real.log c|+1)/(d/2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hi : Integrable (fun z => Real.exp (-s*f z)) mu := by
    apply Integrable.of_bound (C := 1)
    · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul hf))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 z))
  have hl : c * Real.exp (-s*(d/2)) ≤ ∫ z, Real.exp (-s*f z) ∂mu := by
    calc
      _ = ∫ z in S, Real.exp (-s*(d/2)) ∂mu := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ z in S, Real.exp (-s*f z) ∂mu := by
        apply setIntegral_mono_on (integrable_const _) hi.integrableOn hS
        intro z hz
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (le_of_lt hz) (by linarith)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi
  have h := hl.trans (hL s hs.le)
  have he : Real.exp (-s*d) = Real.exp (-s*(d/2))*Real.exp (-s*(d/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,mul_comm c] at h
  have hb := le_of_mul_le_mul_left h (Real.exp_pos _)
  have hsl : s*(d/2) = |Real.log c|+1 := by dsimp [s]; field_simp
  have hlt : Real.exp (-s*(d/2)) < c := by
    rw [← Real.exp_log hc]
    apply Real.exp_lt_exp.mpr
    rw [neg_mul,hsl]
    linarith [neg_abs_le (Real.log c)]
  exact (not_lt_of_ge hb) hlt

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (muPlus muMinus : Measure (NNReal × Real))
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hPositive : IsAdmissibleWienerHopfFactor true muPlus)
    (hNegative : IsAdmissibleWienerHopfFactor false muMinus)
    (hFirst : ∀ (vartheta theta : Real),
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) *
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) :
    ∃ mp mm : Measure (NNReal × Real),
      mp {(0,0)} = 0 ∧ mm {(0,0)} = 0 ∧
      mp {z | z.2 < 0} = 0 ∧ mm {z | 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) mp ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) mm ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) mp) ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) mm) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂muPlus) =
          Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mp)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂muMinus) =
          Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mm)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) mp ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muPlus) =
          Complex.exp (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂mp)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) mm ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muMinus) =
          Complex.exp (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂mm)) := by
  letI : IsProbabilityMeasure muPlus := hPositive.1
  letI : IsProbabilityMeasure muMinus := hNegative.1
  obtain ⟨dp,bp,mp,hdp,hbp,hp0,hps,hpi,hpk,hpt,hpx,hpc,hpD⟩ :=
    Bridges.admissibleSignedConeRepresentationFullDampedV2 true muPlus hPositive
  obtain ⟨dm,bm,mm,hdm,hbm,hm0,hms,hmi,hmk,hmt,hmx,hmc,hmD⟩ :=
    Bridges.admissibleSignedConeRepresentationFullDampedV2 false muMinus hNegative
  have hpsi0 : psi 0 = 0 := by
    have h := hFirst 0 0
    simp at h
    have hn : (p : Complex)+psi 0 ≠ 0 := by
      intro he
      rw [he,div_zero] at h
      norm_num at h
    have he := (eq_div_iff hn).mp h
    simp only [one_mul] at he
    linear_combination he
  let Q := muPlus.prod muMinus
  let T (z : (NNReal × Real) × (NNReal × Real)) :=
    (z.1.1 : Real)+(z.2.1 : Real)
  have hT : Measurable T := by unfold T; fun_prop
  haveI : IsProbabilityMeasure (Q.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  haveI : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  have hsum : Q.map T = expMeasure p := by
    apply Measure.ext_of_charFun
    funext v
    rw [charFun_apply_real,charFun_apply_real,integral_map hT.aemeasurable (by fun_prop)]
    have he : (fun z => Complex.exp ((v : Complex)*(T z : Complex)*Complex.I)) =
        fun z => Complex.exp (Complex.I*(↑(v*(z.1.1 : Real)) : Complex)) *
          Complex.exp (Complex.I*(↑(v*(z.2.1 : Real)) : Complex)) := by
      funext z
      rw [← Complex.exp_add]
      congr 1
      unfold T
      push_cast
      ring
    rw [he,show Q = muPlus.prod muMinus from rfl]
    rw [integral_prod_mul (fun z : NNReal × Real => Complex.exp (Complex.I*(↑(v*(z.1 : Real)) : Complex))) (fun z : NNReal × Real => Complex.exp (Complex.I*(↑(v*(z.1 : Real)) : Complex)))]
    have h := hFirst v 0
    simp only [zero_mul,add_zero,hpsi0] at h
    rw [h]
    have hx := exponentialClockComplexLaplaceTransform p hp
      (-Complex.I*(v : Complex)) (by simp [Complex.mul_re])
    have hfun : (fun x : Real => Complex.exp (-(-Complex.I*(v : Complex))*(x : Complex))) =
        fun x : Real => Complex.exp ((v : Complex)*(x : Complex)*Complex.I) := by
      funext x
      congr 1
      ring
    rw [hfun] at hx
    rw [hx]
    congr 1
    ring
  have hnear (e : Real) (he : 0 < e) : 0 < expMeasure p (Iio e) := by
    change 0 < ((volume : Measure Real).withDensity (exponentialPDF p)) (Iio e)
    rw [withDensity_apply _ measurableSet_Iio]
    have hbound : ENNReal.ofReal (p*Real.exp (-p*e))*volume (Ioo 0 e) ≤
        ∫⁻ x in Iio e, exponentialPDF p x ∂volume := by
      calc
        _ = ∫⁻ x in Ioo 0 e, ENNReal.ofReal (p*Real.exp (-p*e)) ∂volume := by
          rw [lintegral_const,Measure.restrict_apply_univ]
        _ ≤ ∫⁻ x in Ioo 0 e, exponentialPDF p x ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
          rw [exponentialPDF_of_nonneg hx.1.le]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hp.le
          apply Real.exp_le_exp.mpr
          nlinarith [hx.2]
        _ ≤ _ := lintegral_mono_set fun x hx => hx.2
    apply lt_of_lt_of_le _ hbound
    rw [Real.volume_Ioo,sub_zero]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) (ne_of_gt (ENNReal.ofReal_pos.mpr he)))
  have htP (e : Real) (he : 0 < e) : 0 < muPlus {z | (z.1 : Real) < e} := by
    have hh := hnear e he
    rw [← hsum,Measure.map_apply hT measurableSet_Iio] at hh
    have hs : T ⁻¹' Iio e ⊆ {z | (z.1 : Real) < e} ×ˢ univ := by
      intro z hz
      exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right z.2.1.2) hz,mem_univ _⟩
    have hle := measure_mono (μ := Q) hs
    rw [show Q = muPlus.prod muMinus from rfl,Measure.prod_prod,measure_univ,mul_one] at hle
    exact hh.trans_le hle
  have htM (e : Real) (he : 0 < e) : 0 < muMinus {z | (z.1 : Real) < e} := by
    have hh := hnear e he
    rw [← hsum,Measure.map_apply hT measurableSet_Iio] at hh
    have hs : T ⁻¹' Iio e ⊆ univ ×ˢ {z | (z.1 : Real) < e} := by
      intro z hz
      exact ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_left z.1.1.2) hz⟩
    have hle := measure_mono (μ := Q) hs
    rw [show Q = muPlus.prod muMinus from rfl,Measure.prod_prod,measure_univ,one_mul] at hle
    exact hh.trans_le hle
  have hdp0 := drift_zero_of_small_support muPlus (fun z => (z.1 : Real))
    measurable_fst.coe_nnreal_real (fun z => z.1.2) htP dp hdp hpt
  have hdm0 := drift_zero_of_small_support muMinus (fun z => (z.1 : Real))
    measurable_fst.coe_nnreal_real (fun z => z.1.2) htM dm hdm hmt
  have hbp0 := drift_zero_of_small_support muPlus (fun z => |z.2|)
    (continuous_abs.measurable.comp measurable_snd) (fun z => abs_nonneg _)
    hPositive.2.2.1 bp hbp hpx
  have hbm0 := drift_zero_of_small_support muMinus (fun z => |z.2|)
    (continuous_abs.measurable.comp measurable_snd) (fun z => abs_nonneg _)
    hNegative.2.2.1 bm hbm hmx
  refine ⟨mp,mm,hp0,hm0,by simpa using hps,by simpa using hms,
    hpi,hmi,hpk,hmk,?_,?_,?_,?_⟩
  · intro v t
    simpa [hdp0,hbp0] using hpc v t
  · intro v t
    simpa [hdm0,hbm0] using hmc v t
  · intro a c ha hc
    simpa [hdp0,hbp0] using hpD a c ha hc
  · intro a c ha hc
    simpa [hdm0,hbm0] using hmD a c ha hc

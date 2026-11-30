-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveStableHalfWitnessV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:37:38.425659+00:00
-- url     : https://prove2.me/submissions/7ea25581-06f5-4da0-9619-54e92170dea4

import Theorems.hex_76.hex_9f.Thm_Kyprianou_Ch06_WorkerA_existsContinuousLinearBrownianDriver
import Theorems.hex_a9.hex_aa.Thm_Kyprianou_Ch06_WorkerA_brownianPassageHalfStableConstructionData
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_9b.hex_6a.Thm_Kyprianou_Ch06_WorkerA_halfStableLaplaceStrictPositiveMarginals
import Theorems.hex_a3.hex_94.Thm_Kyprianou_Ch06_WorkerA_positiveMarginalsNonnegativePathsOneSidedRegularity
import Theorems.hex_df.hex_38.Thm_Kyprianou_Ch06_WorkerA_monotonePathPartitionVariationBound
import Theorems.hex_1f.hex_88.Thm_Kyprianou_Ch06_WorkerA_boundedVariationZeroDriftTripletFromScaledCharLimit
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Positive rescaling of the pure-imaginary principal square root. -/
theorem sqrt_pure_scale (xi q : Real) (hq : 0 < q) :
    Complex.sqrt ((-2 : Complex)*Complex.I*((xi/q^2 : Real) : Complex)) =
      ((1/q : Real) : Complex)*Complex.sqrt ((-2 : Complex)*Complex.I*(xi : Complex)) := by
  let z : Complex := (-2 : Complex)*Complex.I*(xi : Complex)
  let w : Complex := (-2 : Complex)*Complex.I*((xi/q^2 : Real) : Complex)
  have hzre : z.re = 0 := by simp [z,Complex.mul_re,Complex.mul_im]
  have hwre : w.re = 0 := by
    change ((-2 : Complex)*Complex.I*Complex.ofReal (xi/q^2)).re = 0
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    norm_num <;> ring
  have hzim : z.im = -2*xi := by simp [z,Complex.mul_re,Complex.mul_im]
  have hwim : w.im = -2*(xi/q^2) := by
    change ((-2 : Complex)*Complex.I*Complex.ofReal (xi/q^2)).im = _
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    norm_num <;> ring
  have hzn : ‖z‖ = 2*|xi| := by simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hwn : ‖w‖ = 2*(|xi|/q^2) := by
    simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hq)]
  have hsign : 0 ≤ -2*(xi/q^2) ↔ 0 ≤ -2*xi := by
    rw [← mul_div_assoc,div_nonneg_iff]
    constructor
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim (not_le_of_gt (sq_pos_of_pos hq) h)
    · intro h
      exact Or.inl ⟨h,(sq_pos_of_pos hq).le⟩
  change w.sqrt = _ * z.sqrt
  rw [Complex.sqrt_eq_real_add_ite,Complex.sqrt_eq_real_add_ite,
    hwre,hzre,hwim,hzim,hwn,hzn]
  simp only [add_zero,sub_zero,hsign,
    show (2*(|xi|/q^2)/2 : Real) = |xi|/q^2 by ring,
    show (2*|xi|/2 : Real) = |xi| by ring,
    Real.sqrt_div (abs_nonneg xi),Real.sqrt_sq hq.le]
  push_cast
  ring

theorem solution :
  ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
          Integrable (fun w => Real.exp (-(lambda * X t w))) P ∧
          (∫ w, Real.exp (-(lambda * X t w)) ∂P) =
            Real.exp (-(t : Real) * (lambda ^ (1 / 2 : Real)))) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsIrregularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal, 0 ≤ X t w) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0) := by
  obtain ⟨Omega,m,P,hP,B,hB,hBm,hBc⟩ := WorkerA.existsContinuousLinearBrownianDriver
  letI : MeasurableSpace Omega := m
  letI : IsProbabilityMeasure P := hP
  obtain ⟨T,hT,hm,hnon,hmon,hLap,hchar⟩ :=
    WorkerA.brownianPassageHalfStableConstructionData P B hB hBm hBc
  let X (t : NNReal) (w : Omega) := (1/2 : Real)*T t w
  have hX : IsLevyProcess X P := Kyprianou.Ch01.isLevyProcess_realScale P T (1/2) hT
  have hXm (t : NNReal) : Measurable (X t) := (hm t).const_mul _
  have hXs := WorkerA.publishedLevyToChapterSixSource P X hX hXm
  have hXnon : ∀ᵐ w ∂P, ∀ t, 0 ≤ X t w := Eventually.of_forall
    (fun w t => mul_nonneg (by norm_num) (hnon w t))
  have hXmon : ∀ᵐ w ∂P, Monotone (fun t => X t w) := by
    filter_upwards [hmon] with w hw
    intro a b hab
    exact mul_le_mul_of_nonneg_left (hw hab) (by norm_num)
  have hXL (t : NNReal) (q : Real) (hq : 0 ≤ q) :
      Integrable (fun w => Real.exp (-(q * X t w))) P ∧
      (∫ w, Real.exp (-(q * X t w)) ∂P) = Real.exp (-(t : Real)*q^(1/2 : Real)) := by
    have h := hLap t (q/2) (by positivity)
    have he : (fun w => Real.exp (-(q*X t w))) =
        (fun w => Real.exp (-(q/2)*T t w)) := by
      funext w
      congr 1
      dsimp [X]
      ring
    rw [he]
    simpa only [show (2*(q/2) : Real) = q by ring,Real.sqrt_eq_rpow] using h
  have hreg := WorkerA.positiveMarginalsNonnegativePathsOneSidedRegularity P X
    (WorkerA.halfStableLaplaceStrictPositiveMarginals P X (fun t q hq => by
      simpa only [neg_mul] using hXL t q hq)) hXnon
  have hPath : ∀ᵐ w ∂P, LocallyBoundedVariationOn (fun t => X t w) univ := by
    filter_upwards [hXmon] with w hw
    exact hw.monotoneOn univ |>.locallyBoundedVariationOn
  let q (n : Nat) : Real := 1/((n : Real)+1)
  have hq (n : Nat) : 0 < q n := by dsimp [q]; positivity
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (n : Nat) : NNReal := (q n^2).toNNReal
  have hrval (n : Nat) : (r n : Real) = q n^2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hr : Tendsto r atTop (𝓝[>] (0 : NNReal)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.tendsto_coe.mp ?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [hrval,NNReal.coe_zero,zero_pow (by decide : (2 : Nat) ≠ 0)] using hq0.pow 2
    · exact NNReal.coe_pos.mp (by rw [hrval]; exact sq_pos_of_pos (hq n))
  have hlim (xi : Real) : Tendsto (fun n => charFun
      (P.map (fun w => X (r n) w/(r n : Real))) xi) atTop (𝓝 1) := by
    have he (n : Nat) : charFun (P.map (fun w => X (r n) w/(r n : Real))) xi =
        Complex.exp (-(q n : Complex)*Complex.sqrt ((-2 : Complex)*Complex.I*((xi/2 : Real) : Complex))) := by
      have hfun : (fun w => X (r n) w/(r n : Real)) =
          (fun w => (1/(2*(r n : Real)))*T (r n) w) := by
        funext w
        dsimp [X]
        ring
      rw [hfun,charFun_map_mul_comp (hm _).aemeasurable,hchar,hrval]
      have harg : (1/(2*q n^2))*xi = (xi/2)/q n^2 := by ring
      rw [harg,sqrt_pure_scale (xi/2) (q n) (hq n)]
      congr 1
      push_cast
      field_simp [ne_of_gt (hq n)]
    simp_rw [he]
    have hqc : Tendsto (fun n => (q n : Complex)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hq0
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
      (hqc.neg.mul_const (Complex.sqrt ((-2 : Complex)*Complex.I*((xi/2 : Real) : Complex))))
  refine ⟨Omega,m,P,X,hP,hXs,hXm,hXL,hreg.1,hreg.2,hXnon,?_,?_⟩
  · filter_upwards [hXmon] with w hw
    exact WorkerA.monotonePathPartitionVariationBound (fun t => X t w) hw
  · exact WorkerA.boundedVariationZeroDriftTripletFromScaledCharLimit P X hX hXm hPath r hr hlim

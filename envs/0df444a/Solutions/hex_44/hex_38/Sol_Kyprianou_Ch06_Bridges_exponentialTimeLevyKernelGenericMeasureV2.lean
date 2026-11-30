-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialTimeLevyKernelGenericMeasureV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:58:21.602532+00:00
-- url     : https://prove2.me/submissions/38665d83-1ecf-47e4-b69b-c4c2346693e6

import Theorems.hex_fa.hex_40.Thm_Kyprianou_Ch06_Bridges_exponentialJointKernelGenericTransportV2
import Theorems.hex_bc.hex_f1.Thm_Kyprianou_Ch06_Bridges_exponentialJointFrullaniQuotientV2
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_a2.hex_8f.Thm_Kyprianou_Ch06_Bridges_realLevyExponentialTimeTruncatedMomentV2
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta)) :
    ∃ J : Measure (NNReal × Real),
      J {z | z.2 = 0} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) J) ∧
      (∀ v t : Real, Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J) =
        (p : Complex) / ((p : Complex) - Complex.I * (v : Complex) + psi t)) ∧
      (∀ v t : Real, (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J.restrict {z | 0 < z.2}) =
        (∫ r in Ioi (0 : Real), ∫ w,
          if 0 < X r.toNNReal w then
            (Complex.exp (Complex.I *
              (↑(v*r+t*X r.toNNReal w) : Complex)) - 1) *
                Complex.exp (↑(-p*r) : Complex) / (↑r : Complex)
          else 0 ∂P ∂volume)) ∧
      (∀ v t : Real, (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J.restrict {z | z.2 < 0}) =
        (∫ r in Ioi (0 : Real), ∫ w,
          if X r.toNNReal w < 0 then
            (Complex.exp (Complex.I *
              (↑(v*r+t*X r.toNNReal w) : Complex)) - 1) *
                Complex.exp (↑(-p*r) : Complex) / (↑r : Complex)
          else 0 ∂P ∂volume)) ∧
      (∀ (f : NNReal × Real → Complex) (S : Set Real), Measurable f →
        MeasurableSet S → Integrable f (J.restrict {z | z.2 ∈ S}) →
        (∫ z in {z | z.2 ∈ S}, f z ∂J) =
          ∫ r in Ioi (0 : Real), ∫ w,
            {w | X r.toNNReal w ∈ S}.indicator (fun w =>
              f (r.toNNReal,X r.toNNReal w) *
                Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) := by
  classical
  let A : Set Omega := {w | ¬ ∀ t : NNReal,
    ContinuousWithinAt (fun u : NNReal => X u w) (Ici t) t}
  have hA : P A = 0 := by
    apply (ae_iff).mp
    filter_upwards [hX.2.2.2.2] with w hw t
    exact (hw t).1
  obtain ⟨N,hAN,hNm,hN0⟩ := exists_measurable_superset_of_null hA
  let Z (t : NNReal) (w : Omega) := if w ∈ N then 0 else X t w
  have hZm (t : NNReal) : Measurable (Z t) :=
    Measurable.ite hNm measurable_const (hX.1 t)
  have hZr (w : Omega) (t : NNReal) :
      ContinuousWithinAt (fun u : NNReal => Z u w) (Ici t) t := by
    by_cases hw : w ∈ N
    · simpa [Z,hw] using (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : NNReal => (0 : Real)) (Ici t) t)
    · have hr : ∀ u : NNReal,
          ContinuousWithinAt (fun s : NNReal => X s w) (Ici u) u := by
        by_contra h
        exact hw (hAN h)
      simpa [Z,hw] using hr t
  let Y (r : Real) (w : Omega) := Z r.toNNReal w
  have hY : Measurable (fun q : Real × Omega => Y q.1 q.2) :=
    (AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
      Z hZm hZr).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hYX (r : Real) : ∀ᵐ w ∂P, Y r w = X r.toNNReal w := by
    have hn : ∀ᵐ w ∂P, w ∉ N := by
      rw [ae_iff]
      simpa using hN0
    filter_upwards [hn] with w hw
    simp [Y,Z,hw]
  have hzero : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | Y r w = 0} = 0 := by
    filter_upwards [Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNonCompound 0]
      with r hr
    have he : {w | Y r w = 0} =ᵐ[P] {w | X r.toNNReal w = 0} := by
      filter_upwards [hYX r] with w hw
      change (Y r w = 0) = (X r.toNNReal w = 0)
      rw [hw]
    rw [measure_congr he,hr]
  have hsmall : (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |Y r w|)) ∂P ∂volume) < ⊤ := by
    have hh := Bridges.realLevyExponentialTimeTruncatedMomentV2 P X p psi hp hX hPsi
    have he : (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
        ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |Y r w|)) ∂P ∂volume) =
        (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
        ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |X r.toNNReal w|)) ∂P ∂volume) := by
      apply lintegral_congr
      intro r
      apply lintegral_congr_ae
      filter_upwards [hYX r] with w hw
      rw [hw]
    rwa [he]
  obtain ⟨J,hJ0,hJi,hJk,hJ,hgen⟩ :=
    Bridges.exponentialJointKernelGenericTransportV2 P Y p hp hY hzero hsmall
  refine ⟨J,hJ0,hJi,hJk,?_,?_,?_,?_⟩
  · intro v t
    have h := hJ v t univ MeasurableSet.univ
    simp only [mem_univ,setOf_true,Measure.restrict_univ,Set.indicator_univ] at h
    rw [h]
    have hRe : 0 ≤ (psi t).re := by
      have hb := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun w => Complex.exp (Complex.I * (↑(t*X 1 w) : Complex))) (C := 1)
        (Eventually.of_forall fun w => by simp [Complex.norm_exp,Complex.mul_re])
      rw [hPsi 1 t,Complex.norm_exp] at hb
      have h' : Real.exp (-(psi t).re) ≤ 1 := by simpa [Complex.mul_re] using hb
      exact neg_nonpos.mp (Real.exp_le_one_iff.mp h')
    let z := Complex.I * (v : Complex) - psi t
    have hz : z.re ≤ 0 := by simp [z,Complex.mul_re,hRe]
    have heq : (∫ r in Ioi (0 : Real), ∫ w,
        (Complex.exp (Complex.I*(↑(v*r+t*Y r w) : Complex))-1) *
          Complex.exp (↑(-p*r) : Complex)/(↑r : Complex) ∂P ∂volume) =
      ∫ r in Ioi (0 : Real), (Complex.exp (z*(r : Complex))-1) *
        Complex.exp (-(p : Complex)*(r : Complex))/(r : Complex) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hcast : (r.toNNReal : Real) = r := Real.coe_toNNReal _ hr0.le
      have hbase : (∫ w, Complex.exp (Complex.I*(↑(t*Y r w) : Complex)) ∂P) =
          Complex.exp (-(r : Complex)*psi t) := by
        calc
          _ = ∫ w, Complex.exp (Complex.I*(↑(t*X r.toNNReal w) : Complex)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hYX r] with w hw
            rw [hw]
          _ = _ := by rw [hPsi,hcast]
      have hi : Integrable (fun w => Complex.exp (Complex.I*(↑(t*Y r w) : Complex))) P := by
        apply Integrable.of_bound (C := 1)
        · exact (show Measurable (fun w => Complex.exp (Complex.I*(↑(t*Y r w) : Complex))) by
            have hm : Measurable (Y r) := hY.comp (measurable_const.prodMk measurable_id)
            fun_prop).aestronglyMeasurable
        · exact Eventually.of_forall fun w => by simp [Complex.norm_exp,Complex.mul_re]
      have hfun : (fun w => Complex.exp (Complex.I*(↑(v*r+t*Y r w) : Complex))) =
          fun w => Complex.exp (Complex.I*(↑(v*r) : Complex)) *
            Complex.exp (Complex.I*(↑(t*Y r w) : Complex)) := by
        funext w
        rw [Complex.ofReal_add,mul_add,Complex.exp_add]
      have hinner : (∫ w, Complex.exp (Complex.I*(↑(v*r+t*Y r w) : Complex))-1 ∂P) =
          Complex.exp (z*(r : Complex))-1 := by
        rw [integral_sub (hfun ▸ hi.const_mul _) (integrable_const _)]
        rw [hfun,integral_const_mul,hbase,← Complex.exp_add]
        simp only [integral_const,probReal_univ,one_smul]
        congr 2
        simp [z]
        ring
      rw [show (fun w => (Complex.exp (Complex.I*(↑(v*r+t*Y r w) : Complex))-1) *
          Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) =
          fun w => (Complex.exp (Complex.I*(↑(v*r+t*Y r w) : Complex))-1) *
            (Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) by funext w; ring,
        integral_mul_const,hinner]
      push_cast
      ring
    rw [heq,Bridges.exponentialJointFrullaniQuotientV2 p z hp hz]
    congr 1
    dsimp [z]
    ring
  · intro v t
    have hh := hJ v t (Ioi 0) measurableSet_Ioi
    simp only [mem_Ioi] at hh
    rw [hh]
    apply integral_congr_ae
    filter_upwards [] with r
    apply integral_congr_ae
    filter_upwards [hYX r] with w hw
    simp [Set.indicator_apply,hw]
  · intro v t
    have hh := hJ v t (Iio 0) measurableSet_Iio
    simp only [mem_Iio] at hh
    rw [hh]
    apply integral_congr_ae
    filter_upwards [] with r
    apply integral_congr_ae
    filter_upwards [hYX r] with w hw
    simp [Set.indicator_apply,hw]
  · intro f S hf hS hi
    rw [hgen f S hf hS hi]
    apply integral_congr_ae
    filter_upwards [] with r
    apply integral_congr_ae
    filter_upwards [hYX r] with w hw
    simp [Set.indicator_apply,hw]

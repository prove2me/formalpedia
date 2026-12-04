-- Prove2me | solution 1 for Kyprianou.Ch07.centeredUnitBandPureJumpFullyCompensatedExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T17:24:59.990413+00:00
-- url     : https://prove2.me/submissions/26d58c98-f806-4275-87e7-fde071c8ba79

import Mathlib
import Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- On the closed unit band, zero mean cancels the entire linear
term of a pure-jump characteristic exponent. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hMean : (∫ w, X 1 w ∂P) = 0) :
    (∫⁻ x, ENNReal.ofReal (x^2) ∂Pi) < ⊤ ∧
    ∀ θ : ℝ,
      Integrable (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
        Complex.I * (↑(θ*x):ℂ)) Pi ∧
      ∀ t : NNReal, (∫ w, Complex.exp (Complex.I * (↑(θ*X t w):ℂ)) ∂P) =
        Complex.exp ((t:ℝ) * (∫ x, Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
          Complex.I * (↑(θ*x):ℂ) ∂Pi)) := by
  classical
  let A : Set ℝ := {x | 1 ≤ |x|}
  let S : Set ℝ := {x | |x| < 1}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hAS : A = Sᶜ := by ext x; simp [A,S,not_lt]
  have hPi : ProbabilityTheory.IsLevyMeasure Pi := ⟨hT.1,hT.2.1⟩
  have hBand : ∀ᵐ x ∂Pi, x ∈ Icc (-1:ℝ) 1 := by
    exact ae_iff.mpr hSupp
  have hSq : (∫⁻ x, ENNReal.ofReal (x^2) ∂Pi) < ⊤ := by
    have he : (fun x : ℝ => ENNReal.ofReal (x^2)) =ᵐ[Pi] (fun x => ENNReal.ofReal (min 1 (x^2))) := by
      filter_upwards [hBand] with x hx
      rw [min_eq_right (show x^2 ≤ 1 by nlinarith [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ x+1)])]
    rw [lintegral_congr_ae he]
    exact hPi.2
  have hAfin : Pi A < ⊤ := by
    have hle : Pi A ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
      calc
        Pi A = ∫⁻ x in A, (1:ENNReal) ∂Pi := by simp
        _ = ∫⁻ x in A, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hx' : 1 ≤ |x| := hx
          have hs : 1 ≤ x^2 := by nlinarith [sq_abs x]
          simp [min_eq_left hs]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hPi.2
  letI : IsFiniteMeasure (Pi.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hFirst : Integrable (fun x : ℝ => x) (Pi.restrict A) := by
    apply (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [ae_mono Measure.restrict_le_self hBand] with x hx
    simpa [Real.norm_eq_abs] using abs_le.mpr hx
  obtain ⟨Ω',m',Q,hQ,Y,hY,hTY,hYint,hYmean⟩ :=
    Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1 b Pi hPi hFirst
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  letI : IsProbabilityMeasure (P.map (X 1)) := Measure.isProbabilityMeasure_map (hX.1 1).aemeasurable
  letI : IsProbabilityMeasure (Q.map (Y 1)) := Measure.isProbabilityMeasure_map (hY.1 1).aemeasurable
  have hLaw : P.map (X 1) = Q.map (Y 1) := by
    apply Measure.ext_of_charFun
    funext θ
    simp only [charFun_apply_real, integral_map (hX.1 1).aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)) (P.map (X 1))),
      integral_map (hY.1 1).aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)) (Q.map (Y 1)))]
    have hx : (fun w => Complex.exp ((θ:ℂ)*(X 1 w:ℂ)*Complex.I)) =
        fun w => Complex.exp (Complex.I * (↑(θ*X 1 w):ℂ)) := by
      funext w; congr 1; push_cast; ring
    have hy : (fun w => Complex.exp ((θ:ℂ)*(Y 1 w:ℂ)*Complex.I)) =
        fun w => Complex.exp (Complex.I * (↑(θ*Y 1 w):ℂ)) := by
      funext w; congr 1; push_cast; ring
    rw [hx,hy,hT.2.2.2 1 θ,hTY.2.2.2 1 θ]
  have hcenter : b + (∫ x in A,x ∂Pi) = 0 := by
    rw [← hYmean,← hMean]
    calc
      (∫ w, Y 1 w ∂Q) = ∫ x : ℝ, x ∂(Q.map (Y 1)) :=
        (integral_map (hY.1 1).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂(P.map (X 1)) := by rw [hLaw]
      _ = _ := integral_map (hX.1 1).aemeasurable measurable_id.aestronglyMeasurable
  refine ⟨hSq,?_⟩
  intro θ
  let c : ℂ := Complex.I * (θ:ℂ)
  let g (x : ℝ) := Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
    (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0)
  let j (x : ℝ) := A.indicator (fun x => c*(x:ℂ)) x
  have hg : Integrable g Pi := hT.2.2.1 θ
  have hj : Integrable j Pi := by
    apply (integrable_indicator_iff hA).mpr
    exact hFirst.ofReal.const_mul c
  have hfun : (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
      Complex.I * (↑(θ*x):ℂ)) = fun x => g x - j x := by
    funext x
    by_cases h : |x| < 1
    · simp [g,j,A,not_le.mpr h,h]
    · have hh : 1 ≤ |x| := le_of_not_gt h
      simp [g,j,A,hh,h,c]
      push_cast
      ring
  have hjint : (∫ x, j x ∂Pi) = c * ((∫ x in A, x ∂Pi):ℂ) := by
    rw [show j = A.indicator (fun x => c*(x:ℂ)) by rfl,integral_indicator hA,integral_const_mul,integral_complex_ofReal]
  refine ⟨hfun ▸ hg.sub hj,?_⟩
  intro t
  rw [hT.2.2.2 t θ,hfun,integral_sub hg hj,hjint]
  apply congrArg Complex.exp
  simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_mul, zero_div, sub_zero]
  have hcent : ((∫ x in A,x ∂Pi):ℂ) = -(b:ℂ) := by
    have hr : (∫ x in A,x ∂Pi) = -b := by linarith
    rw [integral_complex_ofReal, hr, Complex.ofReal_neg]
  rw [hcent]
  unfold g c
  push_cast
  ring

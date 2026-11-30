-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.jointCosineWeightedJumpMeasureEqualityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:06:17.39377+00:00
-- url     : https://prove2.me/submissions/4389aaa4-e34e-4b18-92f2-b277da3d67f9

import Theorems.hex_04.hex_31.Thm_Kyprianou_Ch06_Bridges_bivariateJumpExponentSecondDifferenceV2
import Theorems.hex_7c.hex_f2.Thm_Kyprianou_Ch06_Bridges_bivariateCharacteristicIntegralDeterminesMeasureV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution (M N : Measure (NNReal × Real))
    (hMi : ∀ v t : Real, Integrable (fun z =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) M)
    (hNi : ∀ v t : Real, Integrable (fun z =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) N)
    (heq : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N))
    (a b : Real) :
    M.withDensity (fun z => ENNReal.ofReal (2-2*Real.cos (a*(z.1 : Real)+b*z.2))) =
    N.withDensity (fun z => ENNReal.ofReal (2-2*Real.cos (a*(z.1 : Real)+b*z.2))) := by
  let F (v t : Real) (z : NNReal × Real) :=
    Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))
  let G (z : NNReal × Real) := 2-2*Real.cos (a*(z.1 : Real)+b*z.2)
  let W (z : NNReal × Real) := (G z).toNNReal
  have hG (z : NNReal × Real) : 0 ≤ G z := by
    dsimp [G]
    linarith [Real.cos_le_one (a*(z.1 : Real)+b*z.2)]
  have hW : Measurable W := by unfold W G; fun_prop
  have hcoe (z : NNReal × Real) : (↑(W z) : Real) = G z := Real.coe_toNNReal _ (hG z)
  have hkernel (z : NNReal × Real) : (2 : Complex)-F a b z-F (-a) (-b) z = (G z : Complex) := by
    let r : Real := a*(z.1 : Real)+b*z.2
    have hneg : -a*(z.1 : Real) + -b*z.2 = -r := by dsimp [r]; ring
    have hf : F a b z = Complex.exp (Complex.I * (r : Complex)) := rfl
    have hfm : F (-a) (-b) z = Complex.exp (Complex.I * ((-r : Real) : Complex)) := by
      unfold F
      rw [hneg]
    have hg : G z = 2-2*Real.cos r := rfl
    rw [hf,hfm,hg]
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.exp_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,mul_zero,one_mul,sub_zero,Real.exp_zero,Complex.mul_im,
        zero_add,add_zero,Real.cos_neg]
      have h2 : (2 : Complex).re = 2 := by norm_num
      rw [h2]
      ring
    · simp only [Complex.sub_im,Complex.exp_im,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,mul_zero,one_mul,sub_zero,Real.exp_zero,Complex.mul_im,
        zero_add,add_zero,Real.sin_neg]
      norm_num
  have hgi (m : Measure (NNReal × Real))
      (hm : ∀ v t, Integrable (fun z => F v t z - 1) m) : Integrable G m := by
    have hh := ((hm a b).neg.sub (hm (-a) (-b))).re
    apply hh.congr
    filter_upwards [] with z
    have h := congrArg Complex.re (hkernel z)
    change (-(F a b z - 1) - (F (-a) (-b) z - 1)).re = G z
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.ofReal_re] at h ⊢
    have h2 : (2 : Complex).re = 2 := by norm_num
    rw [h2] at h
    linarith
  have hfin (m : Measure (NNReal × Real)) (hm : Integrable G m) :
      IsFiniteMeasure (m.withDensity (fun z => (W z : ENNReal))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hf := (hasFiniteIntegral_iff_norm G).mp hm.hasFiniteIntegral
    convert hf using 2
    funext z
    rw [Real.norm_eq_abs,abs_of_nonneg (hG z),← hcoe z,ENNReal.ofReal_coe_nnreal]
  haveI : IsFiniteMeasure (M.withDensity (fun z => (W z : ENNReal))) := hfin M (hgi M hMi)
  haveI : IsFiniteMeasure (N.withDensity (fun z => (W z : ENNReal))) := hfin N (hgi N hNi)
  have hmass : M.withDensity (fun z => (W z : ENNReal)) =
      N.withDensity (fun z => (W z : ENNReal)) := by
    apply Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
    intro v t
    have h := Kyprianou.Ch06.Bridges.bivariateJumpExponentSecondDifferenceV2
      M N (0,0) (0,0) hMi hNi (by simpa using heq) v t a b
    change (∫ z, F v t z ∂M.withDensity (fun z => (W z : ENNReal))) =
      ∫ z, F v t z ∂N.withDensity (fun z => (W z : ENNReal))
    rw [integral_withDensity_eq_integral_smul hW,integral_withDensity_eq_integral_smul hW]
    have hfun : (fun z => W z • F v t z) =
        fun z => F v t z * (2-F a b z-F (-a) (-b) z) := by
      funext z
      rw [hkernel]
      change ((W z : Real) : Complex) * F v t z = _
      rw [hcoe,mul_comm]
    rw [hfun]
    exact h
  have hW' : (fun z => (W z : ENNReal)) = fun z => ENNReal.ofReal (G z) := by
    funext z
    rw [← hcoe z,ENNReal.ofReal_coe_nnreal]
  rwa [hW'] at hmass

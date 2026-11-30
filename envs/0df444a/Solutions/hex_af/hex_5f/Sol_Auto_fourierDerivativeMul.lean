-- Prove2me | solution 1 for Auto.fourierDerivativeMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:10.746181+00:00
-- url     : https://prove2.me/submissions/efd29ead-ea05-4020-baad-6efb66871482

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℂ) (m : ℕ) (xi : ℝ) :
    iteratedDeriv m
        (FourierTransform.fourier (aux_T (fun x : ℝ ↦ phi x))) xi =
      -((m : ℂ) * iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ phi x)) xi +
        (xi : ℂ) * iteratedDeriv (m + 1)
        (FourierTransform.fourier (fun x : ℝ ↦ phi x)) xi) := by
  let psi : SchwartzMap ℝ ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) phi
  let tau : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℂ ℂ psi
  have hpsi : ∀ x : ℝ, psi x = multiplicationOperatorX (fun x : ℝ ↦ phi x) x := by
    intro x
    change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) phi) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp [multiplicationOperatorX]
  have hpsi_fun : (psi : ℝ → ℂ) = multiplicationOperatorX (fun x : ℝ ↦ phi x) :=
    funext hpsi
  have htau : ∀ x : ℝ, tau x = aux_T (fun x : ℝ ↦ phi x) x := by
    intro x
    simp only [tau, aux_T, SchwartzMap.derivCLM_apply]
    rw [hpsi_fun]
  have hlineTau : LineDeriv.lineDerivOp (1 : ℝ) psi = tau := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, tau, SchwartzMap.derivCLM_apply]
    rw [fderiv_apply_one_eq_deriv]
  have hsmul : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫) phi = psi := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    calc
      ⟪x, (1 : ℝ)⟫ • phi x = (x : ℂ) * phi x := by
        simp
      _ = psi x := by
        rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
        simp only [smul_eq_mul]
  have hDerivPhi :
      SchwartzMap.derivCLM ℂ ℂ (FourierTransform.fourier phi) =
        FourierTransform.fourier (-(2 * Real.pi * Complex.I) • psi) := by
    calc
      SchwartzMap.derivCLM ℂ ℂ (FourierTransform.fourier phi) =
          LineDeriv.lineDerivOp (1 : ℝ) (FourierTransform.fourier phi) := by
        ext x
        simp only [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [fderiv_apply_one_eq_deriv]
      _ = FourierTransform.fourier
          (-(2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫) phi) :=
          SchwartzMap.lineDerivOp_fourier_eq phi (1 : ℝ)
      _ = FourierTransform.fourier (-(2 * Real.pi * Complex.I) • psi) := by rw [hsmul]
  have hFourierTau :
      FourierTransform.fourier tau =
        (2 * Real.pi * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫)
            (FourierTransform.fourier psi) := by
    rw [← hlineTau]
    exact SchwartzMap.fourier_lineDerivOp_eq psi (1 : ℝ)
  have hDerivPhiAt (x : ℝ) :
      deriv (FourierTransform.fourier (phi : ℝ → ℂ)) x =
        -(2 * Real.pi * Complex.I) *
          FourierTransform.fourier (psi : ℝ → ℂ) x := by
    have h := congrArg (fun f : SchwartzMap ℝ ℂ ↦ f x) hDerivPhi
    simpa [SchwartzMap.fourier_coe, smul_eq_mul, mul_assoc] using h
  have hFourierTauAt (x : ℝ) :
      FourierTransform.fourier (tau : ℝ → ℂ) x =
        (2 * Real.pi * Complex.I) * (x : ℂ) *
          FourierTransform.fourier (psi : ℝ → ℂ) x := by
    have h := congrArg (fun f : SchwartzMap ℝ ℂ ↦ f x) hFourierTau
    change FourierTransform.fourier (tau : ℝ → ℂ) x =
      (2 * Real.pi * Complex.I) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ⟪y, (1 : ℝ)⟫)
          (FourierTransform.fourier psi)) x at h
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)] at h
    simpa [SchwartzMap.fourier_coe, smul_eq_mul, mul_assoc] using h
  have htau_fun : (tau : ℝ → ℂ) = aux_T (fun x : ℝ ↦ phi x) := funext htau
  have hbase : FourierTransform.fourier (aux_T (fun x : ℝ ↦ phi x)) =
      fun x : ℝ ↦ -(x : ℂ) *
        deriv (FourierTransform.fourier (phi : ℝ → ℂ)) x := by
    ext x
    rw [← htau_fun, hFourierTauAt, hDerivPhiAt]
    ring
  have hdiff (k : ℕ) :
      Differentiable ℝ (iteratedDeriv k (FourierTransform.fourier (phi : ℝ → ℂ))) := by
    apply ContDiff.differentiable_iteratedDeriv' k
    simpa [SchwartzMap.fourier_coe] using
      (FourierTransform.fourier phi : SchwartzMap ℝ ℂ).smooth (k + 1)
  rw [hbase]
  have hformula : ∀ k : ℕ,
      iteratedDeriv k (fun x : ℝ ↦ -(x •
          deriv (FourierTransform.fourier (phi : ℝ → ℂ)) x)) =
        fun x : ℝ ↦ -((k : ℝ) •
          iteratedDeriv k (FourierTransform.fourier (phi : ℝ → ℂ)) x +
          x • iteratedDeriv (k + 1)
            (FourierTransform.fourier (phi : ℝ → ℂ)) x) := by
    intro k
    induction k with
    | zero =>
        funext x
        simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add]
        rw [iteratedDeriv_one]
        simp
    | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        funext x
        have hiter (j : ℕ) : HasDerivAt
            (iteratedDeriv j (FourierTransform.fourier (phi : ℝ → ℂ)))
            (iteratedDeriv (j + 1) (FourierTransform.fourier (phi : ℝ → ℂ)) x) x := by
          simpa only [iteratedDeriv_succ] using (hdiff j x).hasDerivAt
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
        have hA : HasDerivAt (fun y : ℝ ↦ (k : ℝ) •
            iteratedDeriv k (FourierTransform.fourier (phi : ℝ → ℂ)) y)
            ((k : ℝ) • iteratedDeriv (k + 1)
              (FourierTransform.fourier (phi : ℝ → ℂ)) x) x :=
          (hiter k).const_smul (k : ℝ)
        have hBraw : HasDerivAt
            ((fun y : ℝ ↦ y) •
              iteratedDeriv (k + 1) (FourierTransform.fourier (phi : ℝ → ℂ)))
            (x • iteratedDeriv (k + 1 + 1)
              (FourierTransform.fourier (phi : ℝ → ℂ)) x +
              (1 : ℝ) • iteratedDeriv (k + 1)
                (FourierTransform.fourier (phi : ℝ → ℂ)) x) x := by
          exact HasDerivAt.smul (𝕜' := ℝ) hid (hiter (k + 1))
        have hBfun : ((fun y : ℝ ↦ y) •
            iteratedDeriv (k + 1) (FourierTransform.fourier (phi : ℝ → ℂ))) =
            fun y : ℝ ↦ y •
              iteratedDeriv (k + 1) (FourierTransform.fourier (phi : ℝ → ℂ)) y := by
          rfl
        have hB : HasDerivAt (fun y : ℝ ↦ y •
            iteratedDeriv (k + 1) (FourierTransform.fourier (phi : ℝ → ℂ)) y)
            (x • iteratedDeriv (k + 1 + 1)
              (FourierTransform.fourier (phi : ℝ → ℂ)) x +
              (1 : ℝ) • iteratedDeriv (k + 1)
                (FourierTransform.fourier (phi : ℝ → ℂ)) x) x := by
          rw [← hBfun]
          exact hBraw
        have hsum : HasDerivAt (fun y : ℝ ↦ -((k : ℝ) •
            iteratedDeriv k (FourierTransform.fourier (phi : ℝ → ℂ)) y +
            y • iteratedDeriv (k + 1)
              (FourierTransform.fourier (phi : ℝ → ℂ)) y))
            (-((k : ℝ) • iteratedDeriv (k + 1)
              (FourierTransform.fourier (phi : ℝ → ℂ)) x +
              (x • iteratedDeriv (k + 1 + 1)
                (FourierTransform.fourier (phi : ℝ → ℂ)) x +
              (1 : ℝ) • iteratedDeriv (k + 1)
                (FourierTransform.fourier (phi : ℝ → ℂ)) x))) x := by
          exact (hA.add hB).neg
        rw [hsum.deriv]
        simp [Nat.cast_add]
        ring
  simpa [smul_eq_mul] using congrFun (hformula m) xi
end Auto

-- Prove2me | solution 1 for Auto.aux_inverseFourier_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:49.773317+00:00
-- url     : https://prove2.me/submissions/b35f1494-3c60-4301-a0d9-a6c9ec2520b3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta)
    (hzetaInt : ∀ n : ℕ, n ≤ N → Integrable (iteratedDeriv n zeta)) (x : ℝ) :
    FourierTransformInv.fourierInv (iteratedDeriv N zeta) x =
      (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ N *
        FourierTransformInv.fourierInv zeta x := by
  have hfourier := Real.fourier_iteratedDeriv (N := (N : ℕ∞)) (n := N) hzeta
    (fun n hn => hzetaInt n (by exact_mod_cast hn)) (by simp)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, hfourier]
  simp only [smul_eq_mul]
  have hfactor : 2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
    push_cast
    ring
  rw [hfactor]
end Auto

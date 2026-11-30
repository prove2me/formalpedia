-- Prove2me | solution 1 for Auto.aux_derivativeEstimateForG_iteratedDeriv_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:40:19.868515+00:00
-- url     : https://prove2.me/submissions/efa6bacd-edc0-4772-af4f-8f4a73c88c6b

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
theorem _root_.solution (N : ℕ) (hN : 0 < N) (nu x : ℝ) :
    iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x =
      (-1 : ℝ) ^ N * (descPochhammer ℝ N).eval nu *
        (1 - x) ^ (nu - (N : ℝ)) := by
  have hsub : iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x =
      iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu) x := by
    calc
      iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x =
          -iteratedDeriv N (fun y : ℝ => 1 - (1 - y) ^ nu) x := by
            rw [show (fun y : ℝ => (1 - y) ^ nu - 1) =
              fun y => -(1 - (1 - y) ^ nu) by
                funext y
                ring]
            rw [iteratedDeriv_fun_neg]
      _ = -iteratedDeriv N (-(fun y : ℝ => (1 - y) ^ nu)) x := by
            rw [iteratedDeriv_const_sub hN (1 : ℝ)]
      _ = iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu) x := by
            rw [iteratedDeriv_neg]
            ring
  rw [hsub]
  rw [iteratedDeriv_comp_const_sub N (fun y : ℝ => y ^ nu) 1]
  simp only [smul_eq_mul, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  ring
end Auto

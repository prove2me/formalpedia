-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:13:18.060963+00:00
-- url     : https://prove2.me/submissions/8b724755-f570-4258-9693-562a6cf92601

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_bf.hex_37.Thm_Auto_aux_C_derivativeEstimateForG_le_pow
public import Theorems.hex_3c.hex_32.Thm_Auto_aux_C_faaDiBruno_prod_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : OrderedFinpartition N) :
    C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (2 * N ^ 3 + 15 * N ^ 2 + 12 * N + 2) := by
  calc
    C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (N ^ 2 + 2 * N + 2) *
        (2 : ℝ) ^ (N * (2 * N ^ 2 + 14 * N + 10)) := by
          apply mul_le_mul
          · exact aux_C_derivativeEstimateForG_le_pow N c.length c.length_le
          · exact aux_C_faaDiBruno_prod_bound N c
          · apply Finset.prod_nonneg
            intro j _
            exact aux_C_gaussianBumpDecay_nonneg (c.partSize j) (N + 2)
          · positivity
    _ = (2 : ℝ) ^ (2 * N ^ 3 + 15 * N ^ 2 + 12 * N + 2) := by
      rw [← pow_add]
      congr 1
      ring
end Auto

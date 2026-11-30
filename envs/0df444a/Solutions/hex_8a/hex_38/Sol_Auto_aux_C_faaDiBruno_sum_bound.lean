-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:17:02.608127+00:00
-- url     : https://prove2.me/submissions/5f462276-d093-4216-b827-8b00eb6ca2cd

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_60.hex_6b.Thm_Auto_aux_orderedFinpartition_card_le_two_pow_sq
public import Theorems.hex_59.hex_37.Thm_Auto_aux_C_faaDiBruno_term_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    ∑ c : OrderedFinpartition N,
      C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (2 * N ^ 3 + 16 * N ^ 2 + 12 * N + 2) := by
  let T : ℝ := (2 : ℝ) ^ (2 * N ^ 3 + 15 * N ^ 2 + 12 * N + 2)
  have hsum : ∑ c : OrderedFinpartition N,
      C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (Fintype.card (OrderedFinpartition N) : ℝ) * T := by
    simpa [T, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.univ : Finset (OrderedFinpartition N))
        (fun c => C_derivativeEstimateForG c.length *
          ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) T (by
            intro c _
            exact aux_C_faaDiBruno_term_bound N c))
  have hcard : (Fintype.card (OrderedFinpartition N) : ℝ) ≤ (2 : ℝ) ^ (N ^ 2) := by
    exact_mod_cast aux_orderedFinpartition_card_le_two_pow_sq N
  calc
    ∑ c : OrderedFinpartition N,
      C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (Fintype.card (OrderedFinpartition N) : ℝ) * T := hsum
    _ ≤ (2 : ℝ) ^ (N ^ 2) * T := by gcongr
    _ = (2 : ℝ) ^ (2 * N ^ 3 + 16 * N ^ 2 + 12 * N + 2) := by
      dsimp [T]
      rw [← pow_add]
      congr 1
      ring
end Auto

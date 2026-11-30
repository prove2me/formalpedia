-- Prove2me | solution 1 for Auto.aux_standardBump_leibniz_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:06:56.158451+00:00
-- url     : https://prove2.me/submissions/b4386119-85a7-4ca4-b3b3-33eee5200a3b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_14.hex_f9.Thm_Auto_aux_triangular_le_sq
public import Theorems.hex_d8.hex_fc.Thm_Auto_aux_square_sub_split

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N i : ℕ) (hN : 3 ≤ N) (hi : i ≤ N) :
    N + (4 * m + i ^ 2) +
      ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6) ≤
      4 * m + 2 * N ^ 2 + 4 * N := by
  have htri : (N - i) * (N - i + 1) / 2 ≤ (N - i) ^ 2 :=
    aux_triangular_le_sq (N - i)
  have hsq : i ^ 2 + (N - i) ^ 2 ≤ N ^ 2 := aux_square_sub_split N i hi
  rcases hN.eq_or_lt with rfl | hN
  · interval_cases i <;> omega
  · have hN4 : 4 ≤ N := by omega
    have htail : 5 * (N - i) + 6 ≤ N ^ 2 + 3 * N := by
      calc
        5 * (N - i) + 6 ≤ 5 * N + 6 := by omega
        _ ≤ N ^ 2 + 3 * N := by nlinarith
    nlinarith
end Auto

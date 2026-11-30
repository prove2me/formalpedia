-- Prove2me | solution 1 for Auto.aux_orderedFinpartition_card_le_two_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:03.339022+00:00
-- url     : https://prove2.me/submissions/a9ab1145-2035-410f-a29b-656abe57cbcb

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8a.hex_1f.Thm_Auto_aux_factorial_le_two_pow_sq
public import Theorems.hex_2b.hex_6b.Thm_Auto_aux_orderedFinpartition_card_le_factorial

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
    Fintype.card (OrderedFinpartition N) ≤ 2 ^ (N ^ 2) :=
  (aux_orderedFinpartition_card_le_factorial N).trans
    (aux_factorial_le_two_pow_sq N)
end Auto

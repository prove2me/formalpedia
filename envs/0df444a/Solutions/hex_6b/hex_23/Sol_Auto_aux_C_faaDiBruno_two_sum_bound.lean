-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_two_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:18:17.586186+00:00
-- url     : https://prove2.me/submissions/d84bcbc4-b9f5-4c4f-b6c4-ac334e81daf4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_49.hex_ee.Thm_Auto_aux_N2_raw_right_term_le
public import Theorems.hex_e3.hex_71.Thm_Auto_aux_N2_raw_left_term_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ∑ c : OrderedFinpartition 2,
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 4) ≤
      54 * 3600 * 3600 + 9 * 45600 := by
  let summand : OrderedFinpartition 2 → ℝ := fun c =>
    C_derivativeEstimateForG c.length *
      (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
  change (∑ c : OrderedFinpartition 2, summand c) ≤
    54 * 3600 * 3600 + 9 * 45600
  have hleft : summand ((OrderedFinpartition.extendEquiv 1)
      ⟨OrderedFinpartition.atomic 1, none⟩) ≤ 54 * 3600 * 3600 := by
    exact aux_N2_raw_left_term_le
  have hright (x : Fin (OrderedFinpartition.atomic 1).length) :
      summand ((OrderedFinpartition.extendEquiv 1)
        ⟨OrderedFinpartition.atomic 1, some x⟩) ≤ 9 * 45600 := by
    exact aux_N2_raw_right_term_le x
  have hsumright :
      ∑ x : Fin (OrderedFinpartition.atomic 1).length,
        summand ((OrderedFinpartition.extendEquiv 1)
          ⟨OrderedFinpartition.atomic 1, some x⟩) ≤ 9 * 45600 := by
    simpa [nsmul_eq_mul, OrderedFinpartition.atomic_length] using
      (Finset.sum_le_card_nsmul
        (Finset.univ : Finset (Fin (OrderedFinpartition.atomic 1).length))
        (fun x => summand ((OrderedFinpartition.extendEquiv 1)
          ⟨OrderedFinpartition.atomic 1, some x⟩))
        (9 * 45600) (by
          intro x _
          exact hright x))
  rw [← (OrderedFinpartition.extendEquiv 1).sum_comp]
  simp only [Fintype.sum_sigma, Fintype.sum_unique, OrderedFinpartition.default_eq,
    Fintype.sum_option]
  exact add_le_add hleft hsumright
end Auto

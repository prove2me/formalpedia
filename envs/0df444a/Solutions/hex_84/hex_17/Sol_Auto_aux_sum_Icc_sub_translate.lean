-- Prove2me | solution 1 for Auto.aux_sum_Icc_sub_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:24.443938+00:00
-- url     : https://prove2.me/submissions/90e7a817-6a8f-414e-bfac-cf93cf0527f2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_2d.hex_06.Thm_Auto_aux_sum_range_sub_translate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {A : Type*} [AddCommGroup A]
    (f : ℤ → A) (a : ℤ) (N : ℕ) :
    (∑ z ∈ Finset.Icc a (a + N), (f (z - 1) - f z)) =
      f (a - 1) - f (a + N) := by
  rw [Int.Icc_eq_finset_map]
  simp only [Finset.sum_map, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  have hlen : (a + (N : ℤ) + 1 - a).toNat = N + 1 := by omega
  rw [hlen]
  have h := aux_sum_range_sub_translate f (a - 1) (N + 1)
  convert h using 1 <;> push_cast <;> ring_nf
end Auto

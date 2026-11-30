-- Prove2me | solution 2 for Auto.aux_mainTwisted_finset_four_family_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:57:20.246337+00:00
-- url     : https://prove2.me/submissions/167ca62f-4739-4ff7-9b12-1bda5105ec2a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_bb.hex_fa.Thm_Auto_aux_mainTwisted_ennreal_four_add_sq_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {ι : Type*} (s : Finset ι)
    (a b c d : ι → ℝ≥0∞) :
    (∑ i ∈ s, (a i + b i + c i + d i) ^ 2) ≤
      4 * ((∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, b i ^ 2) +
        (∑ i ∈ s, c i ^ 2) + (∑ i ∈ s, d i ^ 2)) := by
  calc
    (∑ i ∈ s, (a i + b i + c i + d i) ^ 2) ≤
        ∑ i ∈ s, 4 * (a i ^ 2 + b i ^ 2 + c i ^ 2 + d i ^ 2) := by
          exact Finset.sum_le_sum fun i hi => aux_mainTwisted_ennreal_four_add_sq_le _ _ _ _
    _ = 4 * ((∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, b i ^ 2) +
        (∑ i ∈ s, c i ^ 2) + (∑ i ∈ s, d i ^ 2)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
end Auto

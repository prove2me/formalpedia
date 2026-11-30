-- Prove2me | solution 1 for Auto.aux_phiJ_qComplex_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:29.307367+00:00
-- url     : https://prove2.me/submissions/f61faa6d-9a0c-462c-8bae-a006f3975ae4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (q : ℝ → ℝ) (K : Set ℝ)
    (hq : Function.support q ⊆ K) :
    Function.support (aux_phiJ_qComplex q) ⊆ K := by
  intro x hx
  apply hq
  apply Function.mem_support.mpr
  intro hz
  exact (Function.mem_support.mp hx) (by simp [aux_phiJ_qComplex, hz])
end Auto

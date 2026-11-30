-- Prove2me | solution 1 for Auto.aux_mainTwisted_delta_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:51:27.23451+00:00
-- url     : https://prove2.me/submissions/70ddc9eb-5088-4f7f-a315-121a5c558a16

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ) :
    aux_mainTwisted_delta b N =
      fun x => windowBasedBumpFunctions.phiZero b ((N + 1 : ℕ) : ℤ) x +
        (windowBasedBumpFunctions.phiOne b (-((N + 1 : ℕ) : ℤ)) x +
          windowBasedBumpFunctions.phiTwo b (-((N + 1 : ℕ) : ℤ)) x) := by
  funext x
  simp only [aux_mainTwisted_delta, windowBasedBumpFunctions.smoothingPartialSum,
    aux_integerIntervalSum]
  rw [show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by omega]
  have hzeroSet :
      insert ((N : ℤ) + 1) (Finset.Icc (-2 : ℤ) (N : ℤ)) =
        Finset.Icc (-2 : ℤ) ((N : ℤ) + 1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotzero : ((N : ℤ) + 1) ∉ Finset.Icc (-2 : ℤ) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [← hzeroSet, Finset.sum_insert hnotzero]
  have honeSet :
      insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (-1)) =
        Finset.Icc (-((N : ℤ) + 1) : ℤ) (-1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotone : -((N : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ)) (-1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [← honeSet, Finset.sum_insert hnotone]
  simp
  ring
end Auto

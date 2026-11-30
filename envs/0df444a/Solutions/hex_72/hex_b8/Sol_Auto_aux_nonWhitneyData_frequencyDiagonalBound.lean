-- Prove2me | solution 1 for Auto.aux_nonWhitneyData_frequencyDiagonalBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:39.178599+00:00
-- url     : https://prove2.me/submissions/1ca1dd81-9c82-4e58-925b-b81d5e0a1926

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_4c.hex_ca.Thm_Auto_aux_nonWhitneyCorrection_frequency_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1)
    (hcancel : ∀ (j : ℤ) (xi : ℝ),
      aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0) :
    aux_frequencyDiagonalBound (aux_nonWhitneyData a ha phi0 phi1 hpair hcancel) := by
  intro j z hz
  have hnonzero : aux_planeFourier
      (fun v => aux_nonWhitneyCorrectionConstant⁻¹ *
        aux_nonWhitneyCorrection phi0 phi1 a j v) z ≠ 0 := by
    exact Function.mem_support.mp hz
  rw [aux_planeFourier_const_mul] at hnonzero
  apply aux_nonWhitneyCorrection_frequency_support a ha phi0 phi1 hpair j
  apply Function.mem_support.mpr
  intro hzero
  exact hnonzero (by rw [hzero, mul_zero])
end Auto

-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_negative_loss
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:10.788634+00:00
-- url     : https://prove2.me/submissions/19e487c7-4924-4345-b160-dcdef5f6c99c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (hnegative : ι.1.1 < 0) :
    (2 : ℝ) ^ (ι.1.1 + 1) ≤
      2 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by
  let h : ℤ := ι.1.1
  let N : ℕ := h.natAbs
  have hN : (N : ℤ) = -h := by
    simpa [N] using (Int.natAbs_of_nonneg (show 0 ≤ -h by dsimp [h]; omega))
  have hNR : (N : ℝ) = -(h : ℝ) := by
    calc
      (N : ℝ) = ((N : ℤ) : ℝ) := by norm_num
      _ = ((-h : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hN
      _ = -(h : ℝ) := by rw [Int.cast_neg]
  have hneg : h < 0 := by simpa [h] using hnegative
  have hexp : ((h + 1 : ℤ) : ℝ) ≤ 1 - (N : ℝ) / 2 := by
    rw [hNR]
    push_cast
    linarith
  have hpow : Real.rpow 2 ((h + 1 : ℤ) : ℝ) ≤
      Real.rpow 2 (1 - (N : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  change (2 : ℝ) ^ (h + 1) ≤ 2 * Real.rpow 2 (-(N : ℝ) / 2)
  calc
    (2 : ℝ) ^ (h + 1) = Real.rpow 2 ((h + 1 : ℤ) : ℝ) :=
      (Real.rpow_intCast _ _).symm
    _ ≤ Real.rpow 2 (1 - (N : ℝ) / 2) := hpow
    _ = Real.rpow 2 (1 + (-(N : ℝ) / 2)) := by congr 1; ring
    _ = Real.rpow 2 1 * Real.rpow 2 (-(N : ℝ) / 2) :=
      Real.rpow_add (by norm_num) _ _
    _ = 2 * Real.rpow 2 (-(N : ℝ) / 2) := by norm_num
end Auto.aux_caseTwo.ScratchCase2Cohesive

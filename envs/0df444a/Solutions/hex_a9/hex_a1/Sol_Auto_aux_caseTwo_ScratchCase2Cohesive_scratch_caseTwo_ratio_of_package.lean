-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_ratio_of_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:15.126058+00:00
-- url     : https://prove2.me/submissions/4d698d99-2122-41ef-9b5e-95c485bacc1e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_69.hex_d3.Thm_Auto_aux_caseTwo_scratch_negative_distanceBall_scale_ratio_le
public import Theorems.hex_91.hex_30.Thm_Auto_aux_caseTwo_scratch_negative_scale_ratio_sum_le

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
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) :
    scratch_caseTwoLambda γ ι i j * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤
      (2 : ℝ) ^ (ι.1.1 + 1) := by
  let lam : ℝ := scratch_caseTwoLambda γ ι i j
  rcases hP.1 q hqmem with ⟨hq0, hq1⟩
  have hlam : 0 ≤ lam := by
    dsimp [lam, scratch_caseTwoLambda]
    exact mul_nonneg (zpow_pos (by norm_num) _).le
      ((γ.scales_spaced i 1) _).1.le
  have ht0 : 0 < q.1 0 j := (hq0.1 j).1
  have ht1 : 0 < q.1 1 j := (hq1.1 j).1
  have h0 : lam / q.1 0 j ≤ (2 : ℝ) ^ ι.1.1 := by
    dsimp [lam, scratch_caseTwoLambda]
    exact scratch_negative_distanceBall_scale_ratio_le (γ.scales_spaced i 1) hq0
      ι.1.1 hnegative j
  have h1 : lam / q.1 1 j ≤ (2 : ℝ) ^ ι.1.1 := by
    dsimp [lam, scratch_caseTwoLambda]
    exact scratch_negative_distanceBall_scale_ratio_le (γ.scales_spaced i 1) hq1
      ι.1.1 hnegative j
  simpa [lam] using scratch_negative_scale_ratio_sum_le lam (q.1 0 j) (q.1 1 j)
    ι.1.1 hlam ht0 ht1 h0 h1
end Auto.aux_caseTwo.ScratchCase2Cohesive

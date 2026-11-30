-- Prove2me | solution 1 for Auto.aux_diagonalBand_prefix_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:09:49.930332+00:00
-- url     : https://prove2.me/submissions/e3565ede-c266-45eb-bbfa-7f67a1887399

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_6a.hex_dd.Thm_Auto_aux_largeScaleSmoothing_memW0
public import Theorems.hex_2e.hex_5c.Thm_Auto_aux_diagonalBand_partialSum
public import Theorems.hex_ba.hex_34.Thm_Auto_aux_liftLargeScaleSmoothing_tendsto_zero
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D)
    (J : {J : ℕ // 0 < J}) :
    Tendsto (fun H : ℕ => eLpNorm (fun y =>
      (∑ j ∈ Finset.range J.1,
        (∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h (j : ℤ) y)) -
        ∑ j ∈ Finset.range J.1, aux_liftPlaneKernel (D.kernel (j : ℤ)) y) 1 volume)
      atTop (nhds 0) := by
  let P : ℕ → KernelSequence 1 := fun H j y =>
    ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y
  let R : ℕ → KernelSequence 1 := fun H j =>
    aux_liftPlaneKernel
      (aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j))
  have htel (H : ℕ) (j : ℤ) :
      P H j = aux_liftPlaneKernel (D.kernel j) - R H j := by
    funext y
    change (∑ h ∈ Finset.range (H + 1),
      aux_diagonalBandKernel D.kernel D.a h j (y.1 0, y.2 0)) =
        D.kernel j (y.1 0, y.2 0) -
          aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j) (y.1 0, y.2 0)
    simpa only [Finset.sum_apply, Pi.sub_apply] using
      congrFun (aux_diagonalBand_partialSum D hsupport H j) (y.1 0, y.2 0)
  have hRmem (H : ℕ) (j : ℤ) : MemW0 (R H j) := by
    dsimp [R]
    apply liftPlaneKernel_memW0
    apply aux_largeScaleSmoothing_memW0 (D.kernel j) (D.kernel_memW0 j)
    exact mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos D.a_spaced j)
  have hdiff (H : ℕ) :
      (fun y =>
        (∑ j ∈ Finset.range J.1, P H (j : ℤ) y) -
          ∑ j ∈ Finset.range J.1, aux_liftPlaneKernel (D.kernel (j : ℤ)) y) =
        - (fun y => ∑ j ∈ Finset.range J.1, R H (j : ℤ) y) := by
    funext y
    simp_rw [htel]
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_sub_distrib]
    ring
  have hsum : Tendsto (fun H : ℕ =>
      ∑ j ∈ Finset.range J.1, eLpNorm (R H (j : ℤ)) 1 volume)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range J.1)
      (fun j _ => aux_liftLargeScaleSmoothing_tendsto_zero D (j : ℤ))
  have hnorm (H : ℕ) : eLpNorm (fun y =>
      (∑ j ∈ Finset.range J.1, P H (j : ℤ) y) -
        ∑ j ∈ Finset.range J.1, aux_liftPlaneKernel (D.kernel (j : ℤ)) y) 1 volume ≤
      ∑ j ∈ Finset.range J.1, eLpNorm (R H (j : ℤ)) 1 volume := by
    rw [hdiff H, eLpNorm_neg]
    have hsum_le := eLpNorm_sum_le (p := (1 : ℝ≥0∞)) (μ := volume)
      (f := fun j : ℕ => R H (j : ℤ))
      (s := Finset.range J.1)
      (fun j _ => (hRmem H (j : ℤ)).1.aestronglyMeasurable) (by norm_num)
    have hfun : (∑ j ∈ Finset.range J.1, R H (j : ℤ)) =
        (fun y => ∑ j ∈ Finset.range J.1, R H (j : ℤ) y) := by
      funext y
      simp only [Finset.sum_apply]
    rw [← hfun]
    exact hsum_le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) hsum
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [] with H
    exact hnorm H
end Auto

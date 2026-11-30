-- Prove2me | solution 1 for Auto.aux_largeScaleSmoothing_tendsto_integral_norm_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:21.305735+00:00
-- url     : https://prove2.me/submissions/4bbd712a-a1a9-48f4-b407-723ed565f023

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_c2.hex_00.Thm_Auto_affineDiagonalCancellationReduction
public import Theorems.hex_d9.hex_73.Thm_Auto_aux_lMultiplierAtScale_largeScaleConvolution_bound
public import Theorems.hex_6f.hex_80.Thm_Auto_aux_measurePreserving_diagonalShear
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_f0.hex_56.Thm_Auto_aux_weighted_standardBump_translation_tendsto


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane, |aux_largeScaleSmoothing M t v|)
      atTop (nhds 0) := by
  let F : RealPlane → ℝ := fun xq => M (xq.1 + xq.2, xq.2)
  have hF : MemW0 F := by
    change MemW0 (M ∘ aux_diagonalShear)
    exact aux_memW0_comp_continuousLinearEquiv hM aux_diagonalShear
  have hzero (x : ℝ) : (∫ q : ℝ, F (x, q)) = 0 := by
    exact affineDiagonalCancellationReduction M hM hcancel x
  let g : ℝ → ℝ := fun q => ∫ x : ℝ, ‖F (x, q)‖
  have hFint : Integrable F :=
    aux_memW0_integrable_of_addHaar hF
  have hg : Integrable g := by
    simpa [g] using hFint.integral_norm_prod_right
  have hg_nonneg (q : ℝ) : 0 ≤ g q := by
    dsimp [g]
    exact integral_nonneg fun _ => abs_nonneg _
  have houter := aux_weighted_standardBump_translation_tendsto g hg hg_nonneg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0)) houter
  · filter_upwards [] with t
    exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hcoord (xy : RealPlane) :
        aux_largeScaleSmoothing M t (aux_diagonalShear xy) =
          ∫ q : ℝ, F (xy.1, q) * standardBumpRescale t (xy.2 - q) := by
      rcases xy with ⟨x, y⟩
      let A : ℝ → ℝ := fun p =>
        M (x + y - p, y - p) * standardBumpRescale t p
      calc
        aux_largeScaleSmoothing M t (aux_diagonalShear (x, y)) = ∫ p : ℝ, A p := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [A, aux_largeScaleSmoothing, aux_diagonalConvolution, aux_diagonalShear]
        _ = ∫ q : ℝ, A (y - q) :=
          (integral_sub_left_eq_self A volume y).symm
        _ = ∫ q : ℝ, F (x, q) * standardBumpRescale t (y - q) := by
          apply integral_congr_ae
          filter_upwards [] with q
          dsimp [A, F]
          ring_nf
    have hmeasure :
        (∫ xy : RealPlane, |aux_largeScaleSmoothing M t (aux_diagonalShear xy)|) =
          ∫ v : RealPlane, |aux_largeScaleSmoothing M t v| :=
      aux_measurePreserving_diagonalShear.integral_comp
        aux_diagonalShear.toHomeomorph.measurableEmbedding
        (fun v : RealPlane => |aux_largeScaleSmoothing M t v|)
    calc
      (∫ v : RealPlane, |aux_largeScaleSmoothing M t v|) =
          ∫ xy : RealPlane, |aux_largeScaleSmoothing M t (aux_diagonalShear xy)| :=
            hmeasure.symm
      _ = ∫ xy : RealPlane, |∫ q : ℝ,
          F (xy.1, q) * standardBumpRescale t (xy.2 - q)| := by
            apply integral_congr_ae
            filter_upwards [] with xy
            rw [hcoord xy]
      _ ≤ ∫ q : ℝ, (∫ x : ℝ, ‖F (x, q)‖) *
          (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) :=
            aux_lMultiplierAtScale_largeScaleConvolution_bound hF hzero t ht
      _ = ∫ q : ℝ,
          (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) * g q := by
            apply integral_congr_ae
            filter_upwards [] with q
            dsimp [g]
            ring
end Auto

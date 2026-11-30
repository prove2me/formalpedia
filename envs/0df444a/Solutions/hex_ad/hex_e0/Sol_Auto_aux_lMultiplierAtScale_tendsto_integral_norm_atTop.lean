-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_tendsto_integral_norm_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:32.999325+00:00
-- url     : https://prove2.me/submissions/8f9d25dc-ae1e-4c88-b9b9-e69a8c61df6f

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_6f.hex_80.Thm_Auto_aux_measurePreserving_diagonalShear
public import Theorems.hex_22.hex_d3.Thm_Auto_hMultiplier_vanishing_integral
public import Theorems.hex_f0.hex_56.Thm_Auto_aux_weighted_standardBump_translation_tendsto
public import Theorems.hex_d9.hex_73.Thm_Auto_aux_lMultiplierAtScale_largeScaleConvolution_bound
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane, |lMultiplierAtScale γ t i j v|)
      atTop (nhds 0) := by
  let F : RealPlane → ℝ := fun xq => hMultiplier γ i j (xq.1 + xq.2, xq.2)
  have hH : MemW0 (hMultiplier γ i j) := hMultiplier_memDoubleSequence γ i j
  have hF : MemW0 F := by
    change MemW0 (hMultiplier γ i j ∘ aux_diagonalShear)
    exact Auto.aux_memW0_comp_continuousLinearEquiv hH
      aux_diagonalShear
  have hzero (x : ℝ) : (∫ q : ℝ, F (x, q)) = 0 := by
    exact hMultiplier_vanishing_integral γ i j x
  let g : ℝ → ℝ := fun q => ∫ x : ℝ, ‖F (x, q)‖
  have hFint : Integrable F :=
    Auto.aux_memW0_integrable_of_addHaar hF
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
        lMultiplierAtScale γ t i j (aux_diagonalShear xy) =
          ∫ q : ℝ, F (xy.1, q) * standardBumpRescale t (xy.2 - q) := by
      rcases xy with ⟨x, y⟩
      let A : ℝ → ℝ := fun p =>
        hMultiplier γ i j (x + y - p, y - p) * standardBumpRescale t p
      calc
        lMultiplierAtScale γ t i j (aux_diagonalShear (x, y)) = ∫ p : ℝ, A p := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [A, lMultiplierAtScale, aux_diagonalShear]
        _ = ∫ q : ℝ, A (y - q) :=
          (integral_sub_left_eq_self A volume y).symm
        _ = ∫ q : ℝ, F (x, q) * standardBumpRescale t (y - q) := by
          apply integral_congr_ae
          filter_upwards [] with q
          dsimp [A, F]
          ring_nf
    have hmeasure :
        (∫ xy : RealPlane, |lMultiplierAtScale γ t i j (aux_diagonalShear xy)|) =
          ∫ v : RealPlane, |lMultiplierAtScale γ t i j v| :=
      aux_measurePreserving_diagonalShear.integral_comp
        aux_diagonalShear.toHomeomorph.measurableEmbedding
        (fun v : RealPlane => |lMultiplierAtScale γ t i j v|)
    calc
      (∫ v : RealPlane, |lMultiplierAtScale γ t i j v|) =
          ∫ xy : RealPlane, |lMultiplierAtScale γ t i j (aux_diagonalShear xy)| :=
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

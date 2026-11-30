-- Prove2me | solution 1 for Auto.aux_fourierPlane_lMultiplier_vertical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:08.096774+00:00
-- url     : https://prove2.me/submissions/3a426a50-6814-41c1-96b3-4f6e901b255e

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_fa.hex_5c.Thm_Auto_aux_fourierPlane_diagonalConvolution
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (fun p : ℝ =>
          standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
            standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p) (ξ.1 + ξ.2) := by
  have hphi : MemW0 (fun p : ℝ =>
      standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
        standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p) :=
    Auto.aux_memW0_sub
      (aux_standardBumpRescale_memW0
        (aux_spacedSequence_pos (γ.scales_spaced i 1) _))
      (aux_standardBumpRescale_memW0
        (aux_spacedSequence_pos (γ.scales_spaced i 1) _))
  have hl : lMultiplier γ ι i j = fun v => ∫ p : ℝ,
      hMultiplier γ i j (v.1 - p, v.2 - p) *
        (standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
          standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p) := by
    funext v
    unfold lMultiplier
    simp [hzero]
  rw [hl]
  exact aux_fourierPlane_diagonalConvolution (hMultiplier γ i j) _
    (hMultiplier_memDoubleSequence γ i j) hphi ξ
end Auto

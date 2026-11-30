-- Prove2me | solution 1 for Auto.aux_hMultiplier_diagonal_convolution_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:53:25.701474+00:00
-- url     : https://prove2.me/submissions/41a16622-1ad2-47ae-bd41-483d51b3ff8a

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_22.hex_d3.Thm_Auto_hMultiplier_vanishing_integral
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} {rho : ℝ → ℝ} (hrho : MemW0 rho) (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (x y c : ℝ) :
    (∫ p : ℝ, hMultiplier γ i j (x + y - p, y - p) * rho p) =
      ∫ q : ℝ, hMultiplier γ i j (x + q, q) * (rho (y - q) - rho c) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let F : RealPlane → ℝ := fun z => hMultiplier γ i j (aux_diagonalShear z)
  have hF : MemW0 F := by
    exact Auto.aux_memW0_comp_continuousLinearEquiv
      (hMultiplier_memDoubleSequence γ i j) aux_diagonalShear
  let P : RealPlane × ℝ → ℝ := fun z => F z.1 * rho z.2
  have hP : MemW0 P := by
    simpa [P] using hF.aux_mul_prod hrho
  have hshift : MemW0 (P ∘ aux_lMultiplierAtScale_largeScaleShear) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP
      aux_lMultiplierAtScale_largeScaleShear
  have hplain : MemW0 (P ∘ aux_lMultiplierAtScale_largeScaleReorder) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP
      aux_lMultiplierAtScale_largeScaleReorder
  let K : RealPlane × ℝ → ℝ := fun z =>
    F (z.1.1, z.2) * (rho (z.1.2 - z.2) - rho z.1.2)
  have hKmem : MemW0 K := by
    have hsub := Auto.aux_memW0_sub hshift hplain
    convert hsub using 1
    funext z
    rcases z with ⟨⟨u, v⟩, q⟩
    dsimp [P, Function.comp_def, aux_lMultiplierAtScale_largeScaleShear,
      aux_lMultiplierAtScale_largeScaleReorder, K]
    ring
  have hFslice_mem : MemW0 (fun q : ℝ => F (x, q)) :=
    hF.aux_memW0_slice_of_addHaar x
  have hFslice : Integrable (fun q : ℝ => F (x, q)) :=
    Auto.aux_memW0_integrable_of_addHaar hFslice_mem
  have hB : Integrable (fun q : ℝ => F (x, q) * rho y) := hFslice.mul_const _
  have hKslice : Integrable (fun q : ℝ => K ((x, y), q)) :=
    Auto.aux_memW0_integrable_of_addHaar
      (hKmem.aux_memW0_slice_of_addHaar (x, y))
  have hA : Integrable (fun q : ℝ => F (x, q) * rho (y - q)) := by
    have hsum := hKslice.add hB
    refine hsum.congr ?_
    filter_upwards [] with q
    dsimp [K]
    ring
  have hzero : (∫ q : ℝ, F (x, q)) = 0 := by
    simpa [F, aux_diagonalShear] using hMultiplier_vanishing_integral γ i j x
  have hBc : Integrable (fun q : ℝ => F (x, q) * rho c) := hFslice.mul_const _
  have hBzero : (∫ q : ℝ, F (x, q) * rho c) = 0 := by
    rw [integral_mul_const, hzero, zero_mul]
  have hcoordinate :
      (∫ p : ℝ, hMultiplier γ i j (x + y - p, y - p) * rho p) =
        ∫ q : ℝ, F (x, q) * rho (y - q) := by
    let A : ℝ → ℝ := fun p => hMultiplier γ i j (x + y - p, y - p) * rho p
    calc
      (∫ p : ℝ, hMultiplier γ i j (x + y - p, y - p) * rho p) = ∫ p : ℝ, A p := by rfl
      _ = ∫ q : ℝ, A (y - q) := (integral_sub_left_eq_self A volume y).symm
      _ = ∫ q : ℝ, F (x, q) * rho (y - q) := by
        apply integral_congr_ae
        filter_upwards [] with q
        dsimp [A, F, aux_diagonalShear]
        ring_nf
  calc
    (∫ p : ℝ, hMultiplier γ i j (x + y - p, y - p) * rho p) =
        ∫ q : ℝ, F (x, q) * rho (y - q) := hcoordinate
    _ = (∫ q : ℝ, F (x, q) * rho (y - q)) - ∫ q : ℝ, F (x, q) * rho c := by
      rw [hBzero, sub_zero]
    _ = ∫ q : ℝ, F (x, q) * rho (y - q) - F (x, q) * rho c :=
      (integral_sub hA hBc).symm
    _ = ∫ q : ℝ, hMultiplier γ i j (x + q, q) * (rho (y - q) - rho c) := by
      apply integral_congr_ae
      filter_upwards [] with q
      dsimp [F, aux_diagonalShear]
      ring
end Auto

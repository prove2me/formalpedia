-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_translate_negDiagonal_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:15.207896+00:00
-- url     : https://prove2.me/submissions/df060970-7cae-4465-854c-f2c2a2c8bc2b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c2.hex_16.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_hMultiplier_diagonal_differentiable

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
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane) (p : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p := by
  let z : RealPlane := (v.1 - p, v.2 - p)
  let D : ℝ → ℝ := fun t => hMultiplier γ i j (z.1 + t, z.2 + t)
  have hD : DifferentiableAt ℝ D 0 := by
    dsimp [D, z]
    exact ScratchCase2Fourier.hMultiplier_diagonal_differentiable γ i j
      (v.1 - p, v.2 - p)
  have hu : DifferentiableAt ℝ (fun q : ℝ => p - q) p :=
    (differentiableAt_const (c := p)).sub differentiableAt_id
  have hD0 : DifferentiableAt ℝ D (p - p) := by simpa using hD
  have hcomp := hD0.comp p hu
  have heq : (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) =ᶠ[nhds p]
      (fun q : ℝ => D (p - q)) := by
    filter_upwards [] with q
    dsimp [D, z]
    congr 1; ring_nf
  exact hcomp.congr_of_eventuallyEq heq
end Auto.aux_caseTwo.ScratchCase2Cohesive

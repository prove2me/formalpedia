-- Prove2me | solution 1 for Auto.aux_diagonalDerivative_twoDimensionalGaussian_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:56.9319+00:00
-- url     : https://prove2.me/submissions/a01314df-5d8d-4273-be1b-538f9ae1bd48

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d7.hex_39.Thm_Auto_gaussianRescale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (t : Fin 2 → ℝ) (v : RealPlane) :
    aux_diagonalDerivative (twoDimensionalGaussian t 1) v =
      Real.sqrt 2 * deriv (gaussianRescale (t 0)) (W 1 v).1 *
        gaussianRescale (t 1) (W 1 v).2 := by
  have hsqrtPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtSq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  let p : ℝ → ℝ := fun s => ((v.1 + s) + (v.2 + s)) / Real.sqrt 2
  let q : ℝ → ℝ := fun s => (-(v.1 + s) + (v.2 + s)) / Real.sqrt 2
  have hv₁ : HasDerivAt (fun s : ℝ => v.1 + s) 1 0 := by
    simpa using (hasDerivAt_id 0).const_add v.1
  have hv₂ : HasDerivAt (fun s : ℝ => v.2 + s) 1 0 := by
    simpa using (hasDerivAt_id 0).const_add v.2
  have hpraw : HasDerivAt (fun s : ℝ => (v.1 + s) + (v.2 + s)) 2 0 := by
    change HasDerivAt ((fun s : ℝ => v.1 + s) + fun s => v.2 + s) 2 0
    have hsum := hv₁.add hv₂
    norm_num at hsum
    exact hsum
  have hqraw : HasDerivAt (fun s : ℝ => -(v.1 + s) + (v.2 + s)) 0 0 := by
    change HasDerivAt (-(fun s : ℝ => v.1 + s) + fun s => v.2 + s) 0 0
    have hsum := hv₁.neg.add hv₂
    norm_num at hsum
    exact hsum
  have htwoDiv : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    field_simp
    nlinarith [hsqrtSq]
  have hp : HasDerivAt p (Real.sqrt 2) 0 := by
    simpa [p, htwoDiv] using hpraw.div_const (Real.sqrt 2)
  have hq : HasDerivAt q 0 0 := by
    simpa [q] using hqraw.div_const (Real.sqrt 2)
  have hfirstRaw := (gaussianRescale_hasDerivAt (t 0) (p 0)).comp 0 hp
  have hsecondRaw := (gaussianRescale_hasDerivAt (t 1) (q 0)).comp 0 hq
  have hprodRaw := hfirstRaw.mul hsecondRaw
  have hp0 : p 0 = (W 1 v).1 := by
    simp [p, W]
  have hq0 : q 0 = (W 1 v).2 := by
    simp [q, W]
  have hfirstDeriv : deriv (gaussianRescale (t 0)) (p 0) =
      (t 0)⁻¹ * (-2 * Real.pi * ((t 0)⁻¹ * p 0) *
        Auto.gaussian ((t 0)⁻¹ * p 0)) * (t 0)⁻¹ :=
    (gaussianRescale_hasDerivAt (t 0) (p 0)).deriv
  have hdiag : (fun s : ℝ => twoDimensionalGaussian t 1 (v.1 + s, v.2 + s)) =
      (gaussianRescale (t 0) ∘ p) * (gaussianRescale (t 1) ∘ q) := by
    funext s
    simp [twoDimensionalGaussian, W, p, q, Function.comp_apply]
  unfold aux_diagonalDerivative
  rw [hdiag]
  rw [hprodRaw.deriv]
  simp only [Function.comp_apply]
  rw [← hfirstDeriv, hp0, hq0]
  ring
end Auto

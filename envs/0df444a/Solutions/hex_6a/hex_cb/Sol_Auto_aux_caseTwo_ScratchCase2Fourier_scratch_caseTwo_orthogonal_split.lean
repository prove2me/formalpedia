-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:20.287445+00:00
-- url     : https://prove2.me/submissions/0e02113f-560d-4ddb-bd1f-5a28eaf64624

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_91.hex_b6.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_B2_simul_rescale
public import Theorems.hex_63.hex_ca.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_B2_scale_down_sqrt_two
public import Theorems.hex_85.hex_f3.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_decay_two
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (v₀ v₁ lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t (v₀ - v₁) ≤
      9 *
        (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
          scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
            scaledBracketBump 2 t ((v₀ - v₁) / Real.sqrt 2)) := by
  let c : ℝ := Real.sqrt 2
  let u : ℝ := (v₀ - v₁) / c
  let z : ℝ := (v₀ + v₁) / c
  have hc : 0 < c := by
    dsimp [c]
    exact Real.sqrt_pos.2 (by norm_num)
  have hcne : c ≠ 0 := ne_of_gt hc
  have hu : c * u = v₀ - v₁ := by
    dsimp [u]
    field_simp [hcne]
  have hscale : c * (t / c) = t := by
    field_simp [hcne]
  have hres := scratch_B2_simul_rescale c (t / c) u hc
  have hres' : c * scaledBracketBump 2 t (v₀ - v₁) =
      scaledBracketBump 2 (t / c) u := by
    convert hres using 1; simp only [hscale, hu]
  have hleft : c *
      (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t (v₀ - v₁)) =
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) u := by
    rw [show c * (scaledBracketBump 2 lam v₀ *
        scaledBracketBump 2 t (v₀ - v₁)) =
        scaledBracketBump 2 lam v₀ *
          (c * scaledBracketBump 2 t (v₀ - v₁)) by ring, hres']
  have hleft' : c⁻¹ *
      (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) u) =
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t (v₀ - v₁) := by
    rw [← hleft]
    field_simp [hcne]
  have horth := scratch_caseTwo_orthogonal_decay_two v₁ v₀ lam (t / c)
    hlam (div_pos ht hc)
  have horth' :
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) u ≤
        9 * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) v₁ +
          scaledBracketBump 2 lam z * scaledBracketBump 2 (t / c) u) := by
    convert horth using 1 <;> dsimp [u, z, c] <;> ring_nf
  have hsmall₁ := scratch_B2_scale_down_sqrt_two t v₁ ht
  have hsmallu := scratch_B2_scale_down_sqrt_two t u ht
  have hA : 0 ≤ scaledBracketBump 2 lam v₀ :=
    aux_scaledBracketBump_nonneg 2 hlam _
  have hZ : 0 ≤ scaledBracketBump 2 lam z :=
    aux_scaledBracketBump_nonneg 2 hlam _
  have hsumscale :
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) v₁ +
        scaledBracketBump 2 lam z * scaledBracketBump 2 (t / c) u ≤
      c * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
        scaledBracketBump 2 lam z * scaledBracketBump 2 t u) := by
    calc
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) v₁ +
          scaledBracketBump 2 lam z * scaledBracketBump 2 (t / c) u ≤
          scaledBracketBump 2 lam v₀ *
            (c * scaledBracketBump 2 t v₁) +
          scaledBracketBump 2 lam z *
            (c * scaledBracketBump 2 t u) :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall₁ hA)
          (mul_le_mul_of_nonneg_left hsmallu hZ)
      _ = c * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
        scaledBracketBump 2 lam z * scaledBracketBump 2 t u) := by ring
  have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have htargetnonneg : 0 ≤
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
        scaledBracketBump 2 lam z * scaledBracketBump 2 t u := by
    apply add_nonneg <;> apply mul_nonneg <;>
      first
      | exact aux_scaledBracketBump_nonneg 2 hlam _
      | exact aux_scaledBracketBump_nonneg 2 ht _
  change scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t (v₀ - v₁) ≤
    9 * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
      scaledBracketBump 2 lam z * scaledBracketBump 2 t u)
  calc
    scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t (v₀ - v₁) =
        c⁻¹ * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) u) :=
      hleft'.symm
    _ ≤ c⁻¹ *
        (9 * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (t / c) v₁ +
          scaledBracketBump 2 lam z * scaledBracketBump 2 (t / c) u)) :=
      mul_le_mul_of_nonneg_left horth' hcinv
    _ ≤ c⁻¹ *
        (9 * (c * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
          scaledBracketBump 2 lam z * scaledBracketBump 2 t u))) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hsumscale (by norm_num)
      · exact hcinv
    _ = 9 * (scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t v₁ +
      scaledBracketBump 2 lam z * scaledBracketBump 2 t u) := by
      field_simp [hcne]
end Auto.aux_caseTwo.ScratchCase2Fourier

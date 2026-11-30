-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_decay_mul_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:10.229404+00:00
-- url     : https://prove2.me/submissions/23097c5b-d344-4d39-89d2-4d813a94559b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c6.hex_4c.Thm_Auto_aux_caseTwo_scratch_scale_mul_scaledBracketBump_le_one
public import Theorems.hex_5d.hex_bf.Thm_Auto_aux_caseTwo_scratch_integrable_mul_of_continuous_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {rho g : ℝ → ℝ} {A s : ℝ}
    (hrhoCont : Continuous rho) (hA : 0 ≤ A) (hs : 0 < s)
    (hdecay : ∀ p : ℝ, |rho p| ≤ A * scaledBracketBump 3 s p)
    (hg : Integrable g) :
    Integrable (fun p : ℝ => rho p * g p) := by
  have hB (p : ℝ) : scaledBracketBump 3 s p ≤ s⁻¹ := by
    calc
      scaledBracketBump 3 s p = s⁻¹ * (s * scaledBracketBump 3 s p) := by
        field_simp [hs.ne']
      _ ≤ s⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left
          (scratch_scale_mul_scaledBracketBump_le_one 3 s p hs) (inv_nonneg.mpr hs.le)
      _ = s⁻¹ := by ring
  have hbound (p : ℝ) : |rho p| ≤ A * s⁻¹ :=
    (hdecay p).trans (mul_le_mul_of_nonneg_left (hB p) hA)
  exact scratch_integrable_mul_of_continuous_bound hrhoCont
    (mul_nonneg hA (inv_nonneg.mpr hs.le)) hbound hg
end Auto.aux_caseTwo

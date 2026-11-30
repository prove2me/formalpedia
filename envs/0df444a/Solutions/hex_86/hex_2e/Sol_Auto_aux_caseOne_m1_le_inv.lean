-- Prove2me | solution 1 for Auto.aux_caseOne_m1_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:50.366341+00:00
-- url     : https://prove2.me/submissions/e9ca54ab-8266-4093-8d4f-246c4cd56e41

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (N s x : ℝ) (hN : 0 ≤ N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤ s⁻¹ := by
  unfold scaledBracketBumpReal
  have hbase : 1 ≤ 1 + |s⁻¹ * x| := by linarith [abs_nonneg (s⁻¹ * x)]
  have hpow : Real.rpow (1 + |s⁻¹ * x|) (-N) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  calc
    s⁻¹ * Real.rpow (1 + |s⁻¹ * x|) (-N) ≤ s⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hs.le)
    _ = s⁻¹ := by ring
end Auto

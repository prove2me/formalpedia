-- Prove2me | solution 1 for Auto.aux_reduction_hzero_bump_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:28.685605+00:00
-- url     : https://prove2.me/submissions/19cc3794-979e-4b3f-a837-c9dfba163788

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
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

-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_negative_distanceBall_sqrt_scale_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:49:26.047296+00:00
-- url     : https://prove2.me/submissions/21b6fc05-ed10-489a-82c9-fc0b43e94e41

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le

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
    {a b : ℤ → ℝ} (ha : SpacedSequence a) {d : ℕ}
    (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h : ℤ) (hh : h < 0) (j : ℤ) :
    Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1)) ≤ b j := by
  rcases hb with ⟨_, hdist⟩
  have hwithin : WithinSequenceDistance a b d :=
    aux_withinSequenceDistance_of_sequenceDistance_le ha hdist
  have hlow : a (j - (d : ℤ)) ≤ b j := by
    simpa using (hwithin j).1
  have hsp := (ha (j - (d : ℤ) - 1)).2
  have hsp' : 2 * a (j - (d : ℤ) - 1) ≤ a (j - (d : ℤ)) := by
    convert hsp using 1; ring_nf
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hpowpos : 0 < (2 : ℝ) ^ (h + 1) := zpow_pos (by norm_num) _
  have hpowle : (2 : ℝ) ^ (h + 1) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hcoeff : Real.sqrt 2 * (2 : ℝ) ^ (h + 1) ≤ 2 := by
    calc
      Real.sqrt 2 * (2 : ℝ) ^ (h + 1) ≤ 2 * (2 : ℝ) ^ (h + 1) :=
        mul_le_mul_of_nonneg_right hsqrt hpowpos.le
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hpowle (by norm_num)
      _ = 2 := by ring
  calc
    Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1)) =
        (Real.sqrt 2 * (2 : ℝ) ^ (h + 1)) * a (j - (d : ℤ) - 1) := by ring
    _ ≤ 2 * a (j - (d : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hcoeff (ha _).1.le
    _ ≤ a (j - (d : ℤ)) := hsp'
    _ ≤ b j := hlow
end Auto.aux_caseTwo

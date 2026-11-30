-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_negative_distanceBall_scale_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:55.527137+00:00
-- url     : https://prove2.me/submissions/085fcec0-029f-4cd6-9d14-736af3345d23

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
    ((2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1)) / b j ≤ (2 : ℝ) ^ h := by
  have _hh : h < 0 := hh
  rcases hb with ⟨hbspaced, hdist⟩
  have hwithin : WithinSequenceDistance a b d :=
    aux_withinSequenceDistance_of_sequenceDistance_le ha hdist
  have hlow : a (j - (d : ℤ)) ≤ b j := by
    simpa using (hwithin j).1
  have hsp := (ha (j - (d : ℤ) - 1)).2
  have hsp' : 2 * a (j - (d : ℤ) - 1) ≤ a (j - (d : ℤ)) := by
    convert hsp using 1; ring_nf
  have hbpos : 0 < b j := (hbspaced j).1
  apply (div_le_iff₀ hbpos).2
  calc
    (2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1) =
        (2 : ℝ) ^ h * (2 * a (j - (d : ℤ) - 1)) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    _ ≤ (2 : ℝ) ^ h * b j :=
      mul_le_mul_of_nonneg_left (hsp'.trans hlow) (zpow_pos (by norm_num) _).le
end Auto.aux_caseTwo

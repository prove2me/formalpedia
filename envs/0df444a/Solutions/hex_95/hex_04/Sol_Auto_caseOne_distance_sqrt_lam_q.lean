-- Prove2me | solution 1 for Auto.caseOne_distance_sqrt_lam_q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:26.641872+00:00
-- url     : https://prove2.me/submissions/7446f4df-e707-4282-971e-5476e29d8e97

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0c.hex_3e.Thm_Auto_caseOne_within_sqrt_two_smul
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {a q lam : ℤ → ℝ} {d h : ℕ}
    (hq : WithinSequenceDistance a q d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * lam j) q ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : SequenceDistance (fun j => Real.sqrt 2 * lam j) lam ≤ (1 : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within (caseOne_within_sqrt_two_smul lam hlam_mem)
  have hlamdist : SequenceDistance lam a ≤ ((d + h : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within hlam
  have haq : SequenceDistance a q ≤ (d : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hq
  have htail : SequenceDistance lam a + SequenceDistance a q ≤
      ((d + h : ℕ) : WithTop ℕ) + d :=
    add_le_add hlamdist haq
  calc
    SequenceDistance (fun j => Real.sqrt 2 * lam j) q ≤
        SequenceDistance (fun j => Real.sqrt 2 * lam j) lam + SequenceDistance lam q :=
      sequenceDistance_triangle _ _ _
    _ ≤ (1 : WithTop ℕ) + (SequenceDistance lam a + SequenceDistance a q) := by
      gcongr
      exact sequenceDistance_triangle _ _ _
    _ ≤ (1 : WithTop ℕ) + ((d + h : ℕ) : WithTop ℕ) + d := by
      simpa [add_assoc] using htail
    _ ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
      norm_cast
      omega
end Auto

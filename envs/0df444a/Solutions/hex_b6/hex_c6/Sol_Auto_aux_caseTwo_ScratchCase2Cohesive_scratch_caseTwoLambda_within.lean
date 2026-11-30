-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoLambda_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:48.14914+00:00
-- url     : https://prove2.me/submissions/685e841a-45ae-4998-b0d2-68d964bbab1c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_90.hex_db.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_within_backward_shift
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone
public import Theorems.hex_6a.hex_7e.Thm_Auto_aux_withinSequenceDistance_trans
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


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
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hnegative : ι.1.1 < 0) :
    WithinSequenceDistance (γ.scales i 1) (scratch_caseTwoLambda γ ι i)
      (geometricDelta γ + ι.1.1.natAbs) := by
  let a : ℤ → ℝ := γ.scales i 1
  let d : ℕ := geometricDelta γ
  let h : ℤ := ι.1.1
  let ashift : ℤ → ℝ := fun j => a (j - (d : ℤ) - 1)
  let lam : ℤ → ℝ := fun j => (2 : ℝ) ^ (h + 1) * ashift j
  have ha : SpacedSequence a := γ.scales_spaced i 1
  have hashift : SpacedSequence ashift := by
    dsimp [ashift]
    simpa [sub_eq_add_neg, add_assoc] using
      (shift_mem_A ha (-(d : ℤ) - 1))
  have hshift : WithinSequenceDistance a ashift (d + 1) := by
    simpa [a, ashift] using scratch_caseTwo_within_backward_shift a ha d
  have hpowdist : SequenceDistance ashift lam ≤ ((h + 1).natAbs : WithTop ℕ) := by
    simpa [lam] using sequenceDistance_pow_two_smul_le hashift (h + 1)
  have hpow : WithinSequenceDistance ashift lam (h + 1).natAbs :=
    aux_withinSequenceDistance_of_sequenceDistance_le hashift hpowdist
  have hcomp := aux_withinSequenceDistance_trans hshift hpow
  have hle : d + 1 + (h + 1).natAbs ≤ d + h.natAbs := by omega
  have hfinal : WithinSequenceDistance a lam (d + h.natAbs) := by
    intro j
    have hc := hcomp j
    constructor
    · calc
        a (j - ((d + h.natAbs : ℕ) : ℤ)) ≤
            a (j - ((d + 1 + (h + 1).natAbs : ℕ) : ℤ)) := by
              apply aux_spacedSequence_monotone ha
              omega
        _ ≤ lam j := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc.1
    · calc
        lam j ≤ a (j + ((d + 1 + (h + 1).natAbs : ℕ) : ℤ)) := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc.2
        _ ≤ a (j + ((d + h.natAbs : ℕ) : ℤ)) := by
          apply aux_spacedSequence_monotone ha
          omega
  convert hfinal using 1
  funext j
  rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive

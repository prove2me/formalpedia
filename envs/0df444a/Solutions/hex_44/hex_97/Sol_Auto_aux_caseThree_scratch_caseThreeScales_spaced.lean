-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeScales_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:31.66814+00:00
-- url     : https://prove2.me/submissions/3dd23699-5cd6-4316-8125-9700faee62ff

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_69.hex_1f.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_spaced
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus) (b : ℕ)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (scratch_caseThreeScales γ i lamMinus lamPlus b m r) := by
  unfold scratch_caseThreeScales
  exact smul_mem_A (scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b r)
    (pow_pos (by norm_num) _)
end Auto.aux_caseThree

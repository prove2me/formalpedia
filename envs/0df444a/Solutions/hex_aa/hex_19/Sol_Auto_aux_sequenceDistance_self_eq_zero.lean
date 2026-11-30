-- Prove2me | solution 1 for Auto.aux_sequenceDistance_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:11.027621+00:00
-- url     : https://prove2.me/submissions/af64db45-f5c9-4260-b03b-3dc921bcf35f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) : SequenceDistance a a = 0 := by
  apply le_antisymm
  · apply aux_sequenceDistance_le_of_within
    intro j
    simp
  · exact bot_le
end Auto

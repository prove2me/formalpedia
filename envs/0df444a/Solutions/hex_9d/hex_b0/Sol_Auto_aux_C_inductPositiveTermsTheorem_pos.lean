-- Prove2me | solution 1 for Auto.aux_C_inductPositiveTermsTheorem_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:20:01.550142+00:00
-- url     : https://prove2.me/submissions/64b3c238-3a4d-4fe8-b830-33026b199359

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution :
    0 < C_inductPositiveTermsTheorem := by
  unfold C_inductPositiveTermsTheorem
  apply sq_pos_of_pos
  apply add_pos_of_nonneg_of_pos
  · positivity
  · exact Real.sqrt_pos.2 (by norm_num)
end Auto

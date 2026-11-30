-- Prove2me | solution 1 for Auto.aux_terminalVanishingDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:35.54985+00:00
-- url     : https://prove2.me/submissions/1a0a34f8-4ed7-4131-806e-5be7c503af8b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_29.hex_0a.Thm_Auto_aux_terminalSandwichSeminorm_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    VanishingDiagonal n n 1 hn le_rfl (by norm_num) := by
  intro γ hγ i
  rw [aux_terminalSandwichSeminorm_eq_zero hn γ hγ i]
  exact bot_le
end Auto

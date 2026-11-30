-- Prove2me | solution 1 for Auto.aux_whitney_residue_mod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:31.67185+00:00
-- url     : https://prove2.me/submissions/a78e0e39-eddc-4b87-8cc1-cbcd61565d15

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (s : Fin 11) (q : ℕ) :
    (⟨(11 * q + s.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = s := by
  apply Fin.ext
  change (11 * q + s.1) % 11 = s.1
  omega
end Auto

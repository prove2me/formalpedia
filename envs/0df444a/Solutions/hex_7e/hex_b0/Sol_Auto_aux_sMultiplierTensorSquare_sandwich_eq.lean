-- Prove2me | solution 1 for Auto.aux_sMultiplierTensorSquare_sandwich_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:06.47168+00:00
-- url     : https://prove2.me/submissions/94ce3dce-cbe6-47b2-bbf3-1fe80a44bd10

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
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    sandwichKernel γ (aux_sMultiplierTensorSquare γ) i =
      fun j y => sandwichKernel γ (hMultiplier γ) i j y +
        sandwichKernel γ (gaussianDifference γ) i j y := by
  funext j y
  unfold sandwichKernel aux_sMultiplierTensorSquare hMultiplier
  ring
end Auto

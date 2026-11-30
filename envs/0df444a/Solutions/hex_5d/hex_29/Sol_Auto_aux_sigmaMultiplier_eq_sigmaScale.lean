-- Prove2me | solution 1 for Auto.aux_sigmaMultiplier_eq_sigmaScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:26.267468+00:00
-- url     : https://prove2.me/submissions/47dcc617-0e37-425f-ad6f-06e07e10da65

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
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    sigmaMultiplier γ ι i j =
      squareRootGaussianDifference (aux_sigmaScale γ ι i) (aux_sigmaScale_spaced γ ι i) j := by
  funext x
  unfold sigmaMultiplier aux_sigmaScale squareRootGaussianDifference
  split_ifs <;> rfl
end Auto

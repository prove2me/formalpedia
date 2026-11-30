-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.increaseBase_eq_outer_mul_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:31:02.591848+00:00
-- url     : https://prove2.me/submissions/38c08bae-1be6-4798-938c-3c1b17b53f7b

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
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    increaseBase γ hkn i ι j x =
      outerGaussianProduct γ i j x *
        |nMultiplier γ hkn ι i j (x.1 i, x.2 i)| := by
  unfold increaseBase outerGaussianProduct
  ring
end Auto.aux_inductPositiveTerms

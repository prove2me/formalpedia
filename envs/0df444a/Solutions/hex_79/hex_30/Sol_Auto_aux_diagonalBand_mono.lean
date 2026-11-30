-- Prove2me | solution 1 for Auto.aux_diagonalBand_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:25:28.565451+00:00
-- url     : https://prove2.me/submissions/69e6eb52-4836-43b5-97e4-5d1e501034cc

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
theorem _root_.solution {n k : ℕ} {C D : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) (hD : 1 ≤ D) (hCD : C ≤ D) :
    DiagonalBand n k C hk hkn hC →
      DiagonalBand n k D hk hkn hD := by
  intro h γ hγ i
  refine (h γ hγ i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right hCD
  exact Real.rpow_nonneg (by positivity) _
end Auto

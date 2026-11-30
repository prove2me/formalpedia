-- Prove2me | solution 1 for Auto.diagonalBand_implies_vanishingDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:11.656934+00:00
-- url     : https://prove2.me/submissions/b1277225-6dca-42de-ba89-dc167c11c7f9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_26.hex_0c.Thm_Auto_aux_hMultiplier_seminorm_le_symmetricLMultiplierSum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    DiagonalBand n k C hk hkn hC → VanishingDiagonal n k C hk (by omega) hC := by
  intro hband
  unfold VanishingDiagonal
  intro γ hγ i
  exact (aux_hMultiplier_seminorm_le_symmetricLMultiplierSum γ i).trans (hband γ hγ i)
end Auto

-- Prove2me | solution 1 for FD1D.V5.Transport.expected_stateCellCost_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:12.08954+00:00
-- url     : https://prove2.me/submissions/28bcc2d8-733c-4e9f-b658-28fb817e794e

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_f2.hex_51.Thm_FD1D_V5_Transport_expected_haarL2_eq_transportEnergy
import Theorems.hex_45.hex_21.Thm_FD1D_V5_Transport_stateCellCost_pointwise
import Theorems.hex_f4.hex_79.Thm_FD1D_FiniteLaw_expect_add
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_a1.hex_7d.Thm_FD1D_HierarchicalDynamics_stateCellCost_pointwise
import Theorems.hex_c9.hex_e4.Thm_FD1D_expected_area_le_sqrt_l2
import Theorems.hex_a6.hex_18.Thm_FD1D_haarNodeWidth_pos
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    μ.expect (stateCellCost a ha hm) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        Real.sqrt ((1 / 12) *
          μ.expect (Dynamics.stateTransportEnergy a)) := by
  calc
    μ.expect (stateCellCost a ha hm) ≤
        μ.expect (fun x =>
          1 / ((2 ^ L : ℕ) : ℝ) +
            cdfTransportArea
              (haarCombination (haarNodeLeft (L := L))
                (haarNodeWidth (L := L))
                (stateHaarCoefficient a x))) :=
      μ.expect_mono (stateCellCost_pointwise a ha hm)
    _ = 1 / ((2 ^ L : ℕ) : ℝ) +
        μ.expect (fun x =>
          cdfTransportArea
            (haarCombination (haarNodeLeft (L := L))
              (haarNodeWidth (L := L))
              (stateHaarCoefficient a x))) := by
      rw [μ.expect_add, μ.expect_const]
    _ ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
        Real.sqrt
          (μ.expect (fun x =>
            haarL2 (haarNodeLeft (L := L))
              (haarNodeWidth (L := L))
              (stateHaarCoefficient a x))) := by
      gcongr
      exact expected_area_le_sqrt_l2 μ
        (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        (fun x => stateHaarCoefficient a x)
        (fun i => haarNodeWidth_pos i)
    _ = _ := by
      rw [expected_haarL2_eq_transportEnergy a μ hinv]
end FD1D.V5.Transport

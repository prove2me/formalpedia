-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.concrete_nodeCoefficient_crossTerm_symmetry_of_swapInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:23:27.097054+00:00
-- url     : https://prove2.me/submissions/9b041671-0376-4b46-89f4-180e487759c0

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Theorems.hex_34.hex_ea.Thm_FD1D_completeHaar_crossTerm_symmetry_of_invariant_swaps
import Theorems.hex_89.hex_52.Thm_FD1D_HierarchicalDynamics_concrete_haarCoefficient_swapNode
import Theorems.hex_e5.hex_b6.Thm_FD1D_HierarchicalDynamics_concrete_haarCoefficient_strictAncestor

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          (stateDyadicMass a x).nodeCoefficient i *
            (stateDyadicMass a x).nodeCoefficient j) := by
  apply completeHaar_crossTerm_symmetry_of_invariant_swaps
    μ (fun x i => (stateDyadicMass a x).nodeCoefficient i)
    (fun d v => TreeSymmetry.inventorySwap d.isLt v) hinv
  · exact fun d v x => concrete_haarCoefficient_swapNode
      a ha ⟨d, v⟩ x
  · exact fun d v k w hkd x =>
      concrete_haarCoefficient_strictAncestor
        a ha ⟨d, v⟩ ⟨k, w⟩ hkd x
end FD1D.HierarchicalDynamics

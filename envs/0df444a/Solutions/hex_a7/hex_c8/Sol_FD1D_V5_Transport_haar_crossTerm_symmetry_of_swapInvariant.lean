-- Prove2me | solution 1 for FD1D.V5.Transport.haar_crossTerm_symmetry_of_swapInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:14:56.134048+00:00
-- url     : https://prove2.me/submissions/7613ca61-2fac-4c57-a9ca-cf745d7e8ea3

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_1e.hex_4b.Thm_FD1D_V5_Transport_haarCoefficient_swapNode
import Theorems.hex_66.hex_ee.Thm_FD1D_V5_Transport_haarCoefficient_strictAncestor
import Theorems.hex_34.hex_ea.Thm_FD1D_completeHaar_crossTerm_symmetry_of_invariant_swaps


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          stateHaarCoefficient a x i *
            stateHaarCoefficient a x j) := by
  apply completeHaar_crossTerm_symmetry_of_invariant_swaps
    μ (fun x i => stateHaarCoefficient a x i)
    (fun d v => FD1D.TreeSymmetry.inventorySwap d.isLt v) hinv
  · exact fun d v x => haarCoefficient_swapNode a ⟨d, v⟩ x
  · exact fun d v k w hkd x =>
      haarCoefficient_strictAncestor a ⟨d, v⟩ ⟨k, w⟩ hkd x
end FD1D.V5.Transport

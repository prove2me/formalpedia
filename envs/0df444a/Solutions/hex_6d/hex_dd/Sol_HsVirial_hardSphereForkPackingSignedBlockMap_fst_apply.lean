-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingSignedBlockMap_fst_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:21.352878+00:00
-- url     : https://prove2.me/submissions/740e6675-cc9b-40e9-a045-e2a4868743a4

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_c9.hex_8f.Thm_HsVirial_hardSphereBlockCoordinateEquiv_fst_apply

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (z : (Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))
    (i : Fin P.card) :
    ((hardSphereForkPackingSignedBlockMap hT hP z).1 i).1 =
      hardSphereApplyReversal
        (hardSphereForkPackingFlatReversed hT hP
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 0))))
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 0)))) := by
  change ((hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)
      (hardSphereForkPackingFlatSignMap hT hP
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z))).1 i).1 = _
  rw [hardSphereBlockCoordinateEquiv_fst_apply]
  rfl
end HsVirial

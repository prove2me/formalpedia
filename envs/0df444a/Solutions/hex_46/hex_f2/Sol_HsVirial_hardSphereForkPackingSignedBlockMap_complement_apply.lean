-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingSignedBlockMap_complement_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:05.646569+00:00
-- url     : https://prove2.me/submissions/d0a76260-3d90-472d-8a77-ac3542c1a315

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_e9.hex_47.Thm_HsVirial_hardSphereBlockCoordinateEquiv_complement_apply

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
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereForkPackingSignedBlockMap hT hP z).2 i =
      hardSphereApplyReversal
        (hardSphereForkPackingFlatReversed hT hP
          (Fin.natAdd (P.card * 2) i))
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z
          (Fin.natAdd (P.card * 2) i)) := by
  change (hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)
      (hardSphereForkPackingFlatSignMap hT hP
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z))).2 i = _
  rw [hardSphereBlockCoordinateEquiv_complement_apply]
  rfl
end HsVirial

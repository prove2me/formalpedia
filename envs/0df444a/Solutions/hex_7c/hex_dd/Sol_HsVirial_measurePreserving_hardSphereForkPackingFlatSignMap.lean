-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereForkPackingFlatSignMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:55.141486+00:00
-- url     : https://prove2.me/submissions/3b3e396b-7d81-491e-9bbc-ca19c6a095d6

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_f5.hex_57.Thm_HsVirial_measurePreserving_hardSphereApplyReversal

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
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingFlatSignMap hT hP)
      (volume : Measure (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) →
        HSPosition 3))
      (volume : Measure (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) →
        HSPosition 3)) := by
  change MeasurePreserving
    (fun (x : Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) → HSPosition 3)
        (i : Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP)) =>
      hardSphereApplyReversal (hardSphereForkPackingFlatReversed hT hP i) (x i)) volume volume
  exact volume_preserving_pi (fun i =>
    measurePreserving_hardSphereApplyReversal
      (hardSphereForkPackingFlatReversed hT hP i))
end HsVirial

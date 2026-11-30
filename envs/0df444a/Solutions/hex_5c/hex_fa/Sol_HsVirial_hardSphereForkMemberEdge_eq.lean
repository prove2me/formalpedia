-- Prove2me | solution 1 for HsVirial.hardSphereForkMemberEdge_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:52:57.442689+00:00
-- url     : https://prove2.me/submissions/eec97495-b5ff-4159-a967-730f29ce6673

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat}
    (f : HardSphereForkTriple k) (j : Fin 2) :
    hardSphereForkMemberEdge f j =
      s(f.1, hardSphereForkMemberVertex f j) := by
  fin_cases j <;> rfl
end HsVirial

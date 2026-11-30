-- Prove2me | solution 1 for HsVirial.hardSphereTreeParentEdgeFinset_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:14.421907+00:00
-- url     : https://prove2.me/submissions/e40add4c-363b-4a4b-ad48-5a6dba06c374

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_38.hex_98.Thm_HsVirial_hardSphereTreeParentEdge_mem

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeParentEdgeFinset hT ⊆ T := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
  exact hardSphereTreeParentEdge_mem hT i
end HsVirial

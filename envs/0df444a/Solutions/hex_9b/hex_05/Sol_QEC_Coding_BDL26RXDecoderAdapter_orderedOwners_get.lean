-- Prove2me | solution 1 for QEC.Coding.BDL26RXDecoderAdapter.orderedOwners_get
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T22:07:39.755337+00:00
-- url     : https://prove2.me/submissions/f2a26ddf-55ef-42f3-88e6-9b5daf16488b

import Definitions.hex_4b.hex_e9.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Decomposition
import Definitions.hex_81.hex_78.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Coordinates
import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
import Definitions.hex_86.hex_21.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Lifts
import Definitions.hex_b8.hex_44.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Representative
import Definitions.hex_e5.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Graph
import Definitions.hex_19.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Sectors
import Definitions.hex_3f.hex_b2.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Induced
import Definitions.hex_ad.hex_3c.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Budgets
import Definitions.hex_b7.hex_5a.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_LocalComplexes
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_24.hex_72.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph BDL26AlternatingCochain MultiscaleDecoder RXCoarseGraining
open BDL26RZMap1CoordinateBridge (tannerCoboundary0 tannerCoboundary1)
open scoped Classical BigOperators
open BDL26IndexedDecoder BDL26AlternatingCochain
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
open RXCoarseGrainingData
namespace QEC.Coding.BDL26RXDecoderAdapter
theorem _root_.solution (h : i.val % 2 = 0)
    (sigma : (indexedFamily S depth).Syndrome i.succ)
    (j : Fin (rxStepOutput S depth i h sigma).localComponents.length) :
    (orderedOwners S depth i).get ⟨j.val, by
      rw [orderedOwners_length S depth i h sigma]; exact j.isLt⟩ =
      vertexEquiv (state S i.val).presentation (componentOwner S depth i h sigma j) := by
  have hj : j.val < ((Finset.univ : Finset (RXVertex (state S i.val).presentation.X
      (state S i.val).presentation.Q (state S i.val).presentation.Z)).toList.map
        (vertexEquiv (state S i.val).presentation)).length := by
    change j.val < (orderedOwners S depth i).length
    rw [orderedOwners_length S depth i h sigma]
    exact j.isLt
  change ((Finset.univ : Finset (RXVertex (state S i.val).presentation.X
    (state S i.val).presentation.Q (state S i.val).presentation.Z)).toList.map
      (vertexEquiv (state S i.val).presentation))[j.val]'hj = _
  rw [List.getElem_map]
  rfl
end QEC.Coding.BDL26RXDecoderAdapter

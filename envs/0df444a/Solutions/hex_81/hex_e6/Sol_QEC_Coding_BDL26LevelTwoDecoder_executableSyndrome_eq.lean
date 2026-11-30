-- Prove2me | solution 1 for QEC.Coding.BDL26LevelTwoDecoder.executableSyndrome_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T04:37:01.817191+00:00
-- url     : https://prove2.me/submissions/e3eaab5d-9655-4f02-abc7-b6181e62077a

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_65.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDistance
import Definitions.hex_4f.hex_8b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Assembly
import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Theorems.hex_3d.hex_b5.Thm_QEC_Coding_BDL26LevelTwoDecoder_rawSyndrome_cast
import Theorems.hex_1d.hex_cd.Thm_QEC_Coding_BDL26LevelTwoDecoder_rawSyndrome_eq
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoDecoder
open BDL26FiniteTannerSquare BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26RXLocalReplacement BDL26TannerLocalRegularity
open BDL26RZMap1CoordinateBridge
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.presentationXDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.presentationQDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.presentationZDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.presentationFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.edgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.xStarVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.xStarEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.xStarFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionBoundaryVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionBoundaryEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.doubleCylinderVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.doubleCylinderEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.doubleCylinderFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qStarEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qStarVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qSubdivisionVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qSubdivisionEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qDoubleCylinderVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.qDoubleCylinderEdgeDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rx0DecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rx1DecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rx2DecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rxLocalFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rxGlueFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rxFaceDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.zCylinderVertexDecEq
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.rzQExecutableFintype
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.baseXEncodable
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.baseQEncodable
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.baseZEncodable
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.baseFaceEncodable
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionVertexEncodable
attribute [local instance] QEC.Coding.BDL26LevelTwoDecoder.subdivisionEdgeEncodable
open scoped BigOperators
namespace QEC.Coding.BDL26LevelTwoDecoder
theorem _root_.solution (S : OddScale)
    (e : Word (ZMod 2) (levelTwoPresentation S).Q) :
    executableSyndrome S (toExecutableError S e) =
      toExecutableSyndrome S (tannerCoboundary1 (levelTwoPresentation S) e) := by
  let actualError : Word (ZMod 2)
      (BDL26RZLocalReplacement.RZQ (levelOnePresentation S) S) := e
  have h := rawSyndrome_cast (executableLevelOne S) (levelOnePresentation S)
    (executableLevelOne_eq S) (executableLevelOne_admissible S)
    ⟨(BDL26DecodingGraph.rxState S BDL26DecodingGraph.baseState).admissible.toTannerSquareAdmissible⟩ S actualError
  have hr := rawSyndrome_eq (levelOnePresentation S)
    (BDL26DecodingGraph.rxState S BDL26DecodingGraph.baseState).admissible.toTannerSquareAdmissible S actualError
  exact h.trans (congrArg (fun f => toExecutableSyndrome S f) hr)
end QEC.Coding.BDL26LevelTwoDecoder

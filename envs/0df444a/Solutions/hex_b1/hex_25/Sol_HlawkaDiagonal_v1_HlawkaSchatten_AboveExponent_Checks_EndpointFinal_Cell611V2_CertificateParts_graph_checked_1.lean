-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell611V2.CertificateParts.graph_checked_1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:07:21.305679+00:00
-- url     : https://prove2.me/submissions/cfb2b9eb-5ba9-4a73-bde3-53438461b39a

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_9c.hex_6d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell611V2FinalV3
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell611V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell611V2.CertificateParts
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem upload_checkFrom_append (I B : List RatBounds) (xs ys : List Node) :
    checkFrom I B (xs ++ ys) =
      (checkFrom I B xs && checkFrom I (B ++ xs.map Node.bounds) ys) := by
  induction xs generalizing B with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, checkFrom, Bool.true_and]
  | cons x xs ih =>
      simp only [List.cons_append, checkFrom, ih, List.map_cons,
        List.append_assoc, List.nil_append, Bool.and_assoc]


private theorem upload_chunk_000 : checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((nodes.drop 384).take 32) = true := by
  decide +kernel


private theorem upload_chunk_001 : checkFrom inputs.toList ((nodes.take 416).map Node.bounds) ((nodes.drop 416).take 32) = true := by
  decide +kernel


private theorem upload_chunk_002 : checkFrom inputs.toList ((nodes.take 448).map Node.bounds) ((nodes.drop 448).take 32) = true := by
  decide +kernel


private theorem upload_chunk_003 : checkFrom inputs.toList ((nodes.take 480).map Node.bounds) ((nodes.drop 480).take 32) = true := by
  decide +kernel


private theorem upload_chunk_004 : checkFrom inputs.toList ((nodes.take 512).map Node.bounds) ((nodes.drop 512).take 32) = true := by
  decide +kernel


private theorem upload_chunk_005 : checkFrom inputs.toList ((nodes.take 544).map Node.bounds) ((nodes.drop 544).take 32) = true := by
  decide +kernel


private theorem upload_chunk_006 : checkFrom inputs.toList ((nodes.take 576).map Node.bounds) ((nodes.drop 576).take 32) = true := by
  decide +kernel


private theorem upload_chunk_007 : checkFrom inputs.toList ((nodes.take 608).map Node.bounds) ((nodes.drop 608).take 32) = true := by
  decide +kernel


private theorem upload_chunk_008 : checkFrom inputs.toList ((nodes.take 640).map Node.bounds) ((nodes.drop 640).take 32) = true := by
  decide +kernel


private theorem upload_chunk_009 : checkFrom inputs.toList ((nodes.take 672).map Node.bounds) ((nodes.drop 672).take 32) = true := by
  decide +kernel


private theorem upload_chunk_010 : checkFrom inputs.toList ((nodes.take 704).map Node.bounds) ((nodes.drop 704).take 32) = true := by
  decide +kernel


private theorem upload_chunk_011 : checkFrom inputs.toList ((nodes.take 736).map Node.bounds) ((nodes.drop 736).take 32) = true := by
  decide +kernel


private theorem upload_component : checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((nodes.drop 384).take 384) = true := by
  change checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((((nodes.drop 384).take 32) ++ (((nodes.drop 416).take 32) ++ (((nodes.drop 448).take 32) ++ (((nodes.drop 480).take 32) ++ (((nodes.drop 512).take 32) ++ (((nodes.drop 544).take 32) ++ (((nodes.drop 576).take 32) ++ (((nodes.drop 608).take 32) ++ (((nodes.drop 640).take 32) ++ (((nodes.drop 672).take 32) ++ (((nodes.drop 704).take 32) ++ ((nodes.drop 736).take 32))))))))))))) = true
  simp only [upload_checkFrom_append, Bool.and_eq_true_iff]
  exact ⟨upload_chunk_000, ⟨upload_chunk_001, ⟨upload_chunk_002, ⟨upload_chunk_003, ⟨upload_chunk_004, ⟨upload_chunk_005, ⟨upload_chunk_006, ⟨upload_chunk_007, ⟨upload_chunk_008, ⟨upload_chunk_009, ⟨upload_chunk_010, upload_chunk_011⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell611V2.CertificateParts
theorem solution : checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((nodes.drop 384).take 384) = true := by
  exact HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell611V2.CertificateParts.upload_component

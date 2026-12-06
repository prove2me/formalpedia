-- Prove2me | solution 1 for ssc_d1_leaf_ports
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:29.143502+00:00
-- url     : https://prove2.me/submissions/466017d1-934d-4f8c-a240-b353dd9a814a

import Definitions.hex_94.hex_82.Def_SscPortGatherBounds
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

open Ssc Ssc.D1 Ssc.WordCode

/-- Read the incident-edge assignment from a serialized recursive vertex, leaving its
tagged entry and all subsequent vertices in their original positions in the input stream. -/
theorem solution {l r d k e : ℕ} (tag : VertexRecord l r d k) (ports : List (Fin e))
    (x : Fin e→Bool) (tail : List Bool) (s : Store 8)
    (src : s 0=VertexRecord.withPorts ports tag++tail) (input : s 1=List.ofFn x) :
    PortGather.program.proc.result s 0=tag.write++tail ∧ PortGather.program.proc.result s 2=ports.map x := by
  have raw : s 0=TapeCodec.natural.write (ports.map Fin.val).length++
        ((ports.map Fin.val).flatMap TapeCodec.natural.write++(tag.write++tail)) := by
    simpa [VertexRecord.withPorts,List.append_assoc,List.flatMap_map,Function.comp_def] using src
  have out := PortGather.run s (ports.map Fin.val) (tag.write++tail) raw
  refine ⟨out.1,?_⟩
  rw [out.2,input,List.map_map]
  apply List.map_congr_left
  intro j _
  simp [Function.comp_def,PortGather.lookup,j.isLt]

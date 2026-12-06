-- Prove2me | solution 1 for ssc_d1_recorded_graph_parse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:03.721787+00:00
-- url     : https://prove2.me/submissions/a09dfa28-9419-4aad-a11c-e2713d79459b

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_c1.hex_7d.Thm_ssc_d1_vertex_record_codec
private theorem parseItems {A : Type} (c : Ssc.D1.TapeCodec A) (h : c.Exact) (xs : List A) (tail : List Bool) :
    c.items xs.length (xs.flatMap c.write++tail)=some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Ssc.D1.TapeCodec.items,List.append_assoc,h _ _,ih]

private theorem graphRowExact (l r d k : ℕ) : (Ssc.D1.graphRowCodec l r d k).Exact := by
  rintro ⟨ids,z⟩ tail
  have idsExact (ys : List ℕ) (rest : List Bool) :
      Ssc.D1.TapeCodec.natural.list.parse (Ssc.D1.TapeCodec.natural.list.write ys++rest)=some (ys,rest) := by
    simp only [Ssc.D1.TapeCodec.list,List.append_assoc,Ssc.D1.TapeCodec.natural_exact _ _]
    exact parseItems _ Ssc.D1.TapeCodec.natural_exact ys rest
  simp [Ssc.D1.graphRowCodec,Ssc.D1.TapeCodec.pair,List.append_assoc,idsExact,Ssc.D1.VertexRecord.tapeCodec,ssc_d1_vertex_record_codec]

private theorem sideWords {α : Type} {e l r d k : ℕ} (xs : List α) (ports : α→List (Fin e))
    (refs : α→Ssc.D1.VertexRecord l r d k) :
    ((xs.map (fun i=>((ports i).map Fin.val,refs i))).flatMap (Ssc.D1.graphRowCodec l r d k).write)=
      xs.flatMap (fun i=>(refs i).withPorts (ports i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    congr 1
    simp [Ssc.D1.graphRowCodec,Ssc.D1.TapeCodec.pair,Ssc.D1.TapeCodec.list,Ssc.D1.VertexRecord.tapeCodec,
      Ssc.D1.VertexRecord.withPorts,List.flatMap_map,List.append_assoc]

theorem solution {A : Type} {l r d k : ℕ} (G : Ssc.D1.PortNetwork A)
    (refs : Fin G.left ⊕ Fin G.right → Ssc.D1.VertexRecord l r d k) (tail : List Bool) :
    Ssc.D1.readFrame l r d k (G.frameBits refs++tail)=some (G.recordsOf refs,tail) := by
  let T := G.recordsOf refs
  let c := Ssc.D1.graphRowCodec l r d k
  let left := (List.finRange G.left).flatMap (fun i=>(refs (.inl i)).withPorts (G.leftPort i))
  let right := (List.finRange G.right).flatMap (fun i=>(refs (.inr i)).withPorts (G.rightPort i))
  have leftLen : T.left.length=G.left := by simp [T,Ssc.D1.PortNetwork.recordsOf]
  have rightLen : T.right.length=G.right := by simp [T,Ssc.D1.PortNetwork.recordsOf]
  have leftWord : T.left.flatMap c.write=left := sideWords _ _ _
  have rightWord : T.right.flatMap c.write=right := sideWords _ _ _
  have a := parseItems c (graphRowExact l r d k) T.left (right++tail)
  have b := parseItems c (graphRowExact l r d k) T.right tail
  rw [leftLen,leftWord] at a
  rw [rightLen,rightWord] at b
  change Ssc.D1.readFrame l r d k ((Ssc.D1.TapeCodec.natural.write G.edges++(Ssc.D1.TapeCodec.natural.write G.left++
    (Ssc.D1.TapeCodec.natural.write G.right++(left++right))))++tail)=_
  simp [Ssc.D1.readFrame,List.append_assoc,Ssc.D1.TapeCodec.natural_exact _ _,c,a,b,T,Ssc.D1.PortNetwork.recordsOf] at *

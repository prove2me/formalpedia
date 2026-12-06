-- Prove2me | solution 1 for ssc_d1_recorded_graph_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:24.999483+00:00
-- url     : https://prove2.me/submissions/3c2032af-02c2-4c93-9bd6-27802bf68383

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
private theorem pointerBits {n : ℕ} (xs : List (Fin n)) :
    (xs.flatMap (fun i => Ssc.D1.TapeCodec.natural.write i.val)).length≤xs.length*n := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := i.isLt
    simp only [List.flatMap_cons,List.length_append,Ssc.D1.TapeCodec.natural_size,List.length_cons,Nat.succ_mul]
    omega

private theorem vertexWordSize {n l r d k B : ℕ} (xs : List (Fin n)) (z : Ssc.D1.VertexRecord l r d k)
    (bound : z.write.length≤B) : (z.withPorts xs).length≤B+1+xs.length*(n+1) := by
  simp only [Ssc.D1.VertexRecord.withPorts,List.length_append,Ssc.D1.TapeCodec.natural_size,Nat.mul_add,mul_one]
  have total := pointerBits xs
  omega

private theorem sideWordSize {α : Type} {n l r d k B : ℕ} (ports : α → List (Fin n))
    (records : α → Ssc.D1.VertexRecord l r d k) (bound : ∀ i, (records i).write.length≤B) (xs : List α) :
    (xs.flatMap (fun i=>(records i).withPorts (ports i))).length≤xs.length*(B+1)+(xs.flatMap ports).length*(n+1) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := vertexWordSize (ports i) (records i) (bound i)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

theorem solution {A : Type} {d k l r B Δ : ℕ} (G : Ssc.D1.PortNetwork A) (valid : G.Valid Δ)
    (refs : Fin G.left ⊕ Fin G.right → Ssc.D1.VertexRecord l r d k) (bound : ∀ i, (refs i).write.length≤B) :
    (G.frameBits refs).length≤G.edges+(G.left+G.right)+3+(G.left+G.right)*(B+1)+2*G.edges*(G.edges+1) := by
  have left := sideWordSize G.leftPort (fun i=>refs (.inl i)) (fun i=>bound (.inl i)) (List.finRange G.left)
  have right := sideWordSize G.rightPort (fun i=>refs (.inr i)) (fun i=>bound (.inr i)) (List.finRange G.right)
  have lp := valid.1.length_eq
  have rp := valid.2.1.length_eq
  simp only [List.length_finRange] at lp rp
  simp only [List.length_finRange,lp,rp] at left right
  simp only [Ssc.D1.PortNetwork.frameBits,List.length_append,Ssc.D1.TapeCodec.natural_size]
  nlinarith only [left,right]

-- Prove2me | solution 1 for ssc_d1_packet_record_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:42.747383+00:00
-- url     : https://prove2.me/submissions/dc2103b3-2d11-44c6-bf1a-b98b972e86ba

import Definitions.hex_cb.hex_4c.Def_SscPacketCodec
import Theorems.hex_0d.hex_d6.Thm_ssc_d1_packet_storage_size
import Theorems.hex_2e.hex_6e.Thm_ssc_d1_child_ports
namespace PacketRecordProof
open Ssc.D1

private theorem flat {A B : Type} {l : List A} (f : A→List B) (M : ℕ) (small : ∀ x∈l, (f x).length≤M) :
    (l.flatMap f).length≤l.length*M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have here := small x (by simp)
    have rest := ih (fun z hz => small z (List.mem_cons_of_mem _ hz))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

private theorem natLen (n : ℕ) : (TapeCodec.natural.write n).length=n+1 := by simp [TapeCodec.natural]

private theorem listBound {A : Type} (codec : TapeCodec A) {xs : List A} {M : ℕ}
    (small : ∀x∈xs, (codec.write x).length≤M) :
    (codec.list.write xs).length≤xs.length+1+xs.length*M := by
  change (TapeCodec.natural.write xs.length++xs.flatMap codec.write).length≤_
  rw [List.length_append,natLen]
  gcongr
  exact flat _ _ small

private theorem vectorBound {A : Type} (codec : TapeCodec A) {m M : ℕ} (v : Vector A m)
    (small : ∀i, (codec.write (v.get i)).length≤M) : ((codec.vector m).write v).length≤m*M := by
  have bound : ∀x∈v.toList, (codec.write x).length≤M := by
    intro x hx
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
    subst x
    rw [Vector.getElem_toList]
    have hidx : i<m := by simpa using hi
    have eq : v.get ⟨i,hidx⟩=v[i] := rfl
    simpa only [eq] using small ⟨i,hidx⟩
  simpa only [TapeCodec.vector,Vector.length_toList] using flat codec.write M bound

private theorem ofFnGet {A : Type} {n : ℕ} (f : Fin n→A) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp
end PacketRecordProof

theorem solution {K X : Type} [Fintype K] [DecidableEq K] {n a r p m s w : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (placement : Function.Injective L.place) (ops : Ssc.D1.RingCode X) (scalar : ℕ→X)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K) (β : Ssc.D1.ModeCode (L.counts p) p)
    (ins : Fin m ≃ L.PacketIncoming p g k) (outs : Fin s ≃ L.PacketOutgoing p g k)
    (codec : Ssc.D1.TapeCodec X) (width : ∀ x, (codec.write x).length=w) :
    let R := 2^a
    let P := 2*R
    let F := (n+1)+n*(P+1+w)
    let T := L.storePacket ops scalar W Q g k β ins outs
    ((Ssc.D1.TapeCodec.packet codec m).write T).length ≤
      m*(p+1)+(R+1)+R*((P+1)+F+m*w)+(s+1)+s*((p+1)+F) := by
  let R := 2^a
  let P := 2*R
  let F := (n+1)+n*(P+1+w)
  let T := L.storePacket ops scalar W Q g k β ins outs
  have form (weight : Fin n→X) : ((Ssc.D1.TapeCodec.form codec).write (L.portForm ops g k weight)).length≤F := by
    have ports := (ssc_d1_child_ports L placement g).2.1 k
    have indices (x) (hx : x∈L.portForm ops g k weight) : x.1≤P := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      split
      · exact List.idxOf_le_length.trans ports
      · exact Nat.zero_le _
    have bound := PacketRecordProof.listBound (Ssc.D1.TapeCodec.natural.pair codec)
      (M:=P+1+w) (xs:=L.portForm ops g k weight) (fun x hx => by
        change (Ssc.D1.TapeCodec.natural.write x.1++codec.write x.2).length≤_
        rw [List.length_append,PacketRecordProof.natLen,width]
        have := indices x hx
        omega)
    simpa [Ssc.D1.TapeCodec.form,Ssc.D1.TileLayout.portForm,F] using bound
  have port := (ssc_d1_child_ports L placement g).2.1 k
  have order : T.rows.length≤R := (ssc_d1_packet_storage_size L placement ops scalar W Q g k β ins outs).1
  have sources : T.sources.length=s := (ssc_d1_packet_storage_size L placement ops scalar W Q g k β ins outs).2.2.1
  have target : ((Ssc.D1.TapeCodec.natural.vector m).write T.target).length≤m*(p+1) := by
    apply PacketRecordProof.vectorBound
    intro i
    change (Ssc.D1.TapeCodec.natural.write ((Vector.ofFn _).get i)).length≤_
    rw [PacketRecordProof.natLen,PacketRecordProof.ofFnGet]
    exact Nat.succ_le_succ (Nat.le_of_lt_succ (β g (ins i).val).isLt)
  have row : ∀ z∈T.rows, ((Ssc.D1.TapeCodec.row codec m).write z).length≤(P+1)+F+m*w := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    let stored := L.storeRow ops W Q g k ins j
    change (Ssc.D1.TapeCodec.natural.write stored.selectorPort++
      ((Ssc.D1.TapeCodec.form codec).write stored.columns++(codec.vector m).write stored.modes)).length≤_
    simp only [List.length_append,PacketRecordProof.natLen]
    have idx : stored.selectorPort≤P := List.idxOf_le_length.trans port
    have val : ((Ssc.D1.TapeCodec.form codec).write stored.columns).length≤F := form _
    have modes := PacketRecordProof.vectorBound codec stored.modes (fun i=>(width _).le)
    omega
  have src : ∀ z∈T.sources, ((Ssc.D1.TapeCodec.natural.pair (Ssc.D1.TapeCodec.form codec)).write z).length≤(p+1)+F := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    let stored := L.storeSource ops scalar g k β (outs j)
    change (Ssc.D1.TapeCodec.natural.write stored.1++(Ssc.D1.TapeCodec.form codec).write stored.2).length≤_
    rw [List.length_append,PacketRecordProof.natLen]
    have ex : stored.1≤p := Nat.le_of_lt_succ (β (outs j).val.1 ⟨g,(outs j).val.2⟩).isLt
    have val : ((Ssc.D1.TapeCodec.form codec).write stored.2).length≤F := form _
    omega
  have rowSum := PacketRecordProof.listBound (Ssc.D1.TapeCodec.row codec m) row
  have sourceSum := PacketRecordProof.listBound (Ssc.D1.TapeCodec.natural.pair (Ssc.D1.TapeCodec.form codec)) src
  rw [sources] at sourceSum
  have adjusted := Nat.mul_le_mul_right ((P+1)+F+m*w) order
  change (((Ssc.D1.TapeCodec.natural.vector m).write T.target)++
    ((Ssc.D1.TapeCodec.row codec m).list.write T.rows++
      (Ssc.D1.TapeCodec.natural.pair (Ssc.D1.TapeCodec.form codec)).list.write T.sources)).length≤_
  simp only [List.length_append]
  change ((Ssc.D1.TapeCodec.natural.vector m).write T.target).length+
    (((Ssc.D1.TapeCodec.row codec m).list.write T.rows).length+
      ((Ssc.D1.TapeCodec.natural.pair (Ssc.D1.TapeCodec.form codec)).list.write T.sources).length)≤
      m*(p+1)+(R+1)+R*((P+1)+F+m*w)+(s+1)+s*((p+1)+F)
  omega

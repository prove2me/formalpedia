-- Prove2me | solution 1 for ssc_d1_child_directory_records
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:26.625073+00:00
-- url     : https://prove2.me/submissions/1ee8ba7e-9236-4a34-ac3d-29bfb9a0db44

import Definitions.hex_71.hex_23.Def_SscBirthDirectory
import Theorems.hex_9c.hex_43.Thm_ssc_d1_ordered_packet_budget
import Theorems.hex_50.hex_e9.Thm_ssc_d1_generated_packet_value

open Ssc Ssc.D1

theorem solution {s prec a d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic)
    (root G : PortNetwork (integralTower f (k+1))) (S : PacketBirth.Data G.left G.right G.edges a d k p)
    (lr : ∀v,∀j∈G.leftPort v,S.L.rowSide j=S.B.leftColors v)
    (rr : ∀v,∀j∈G.rightPort v,S.L.colSide j=S.B.rightColors v)
    (old : Fin G.left ⊕ Fin G.right → VertexRecord root.left root.right d k)
    (dim : f.natDegree=d+1) (coef : ∀i : Fin (d+1),S.low.get i=(f.coeff i.val:ZMod (2^(p+1))))
    (inj : Function.Injective S.L.place) (edges : G.edges≤root.edges) (tiles : (2^a)^1000≤s)
    (bits : p+1≤prec+64*root.edges*s)
    (valid : ∀i,(old i).write.length≤VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      (old i).ValidAt root.arity s (prec+64*root.edges*s) (G.arity i) ∧
      ∀args,(old i).value mon (fun v=>RingCode.bitVector (p:=v) S.modulus) root args=G.entryOf i args) :
    let H := BirthDirectory.graph mon G S lr rr
    let labels := BirthDirectory.childRecord mon G S lr rr old
    ∀i,(labels i).write.length≤VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      (labels i).ValidAt root.arity s (prec+64*root.edges*s) (H.arity i) ∧
      ∀args,(labels i).value mon (fun v=>RingCode.bitVector (p:=v) S.modulus) root args=H.entryOf i args := by
  intro H labels
  let order := NetworkOrder.retained S.B.leftColors S.B.rightColors S.B.target
  let low := fun v=>RingCode.bitVector (p:=v) S.modulus
  intro i
  cases i with
  | inl i =>
    let v := order.decode i
    cases eq : v with
    | inl j =>
      have tag : labels (.inl i)=old (.inl j.val) := by
        change Sum.elim _ _ v=_
        rw [eq]; rfl
      have ar : H.arity (.inl i)=G.arity (.inl j.val) := by
        change (S.L.retainedPorts _ _ _ _ lr rr S.B.target v).length=(G.leftPort j.val).length
        rw [eq]; simp [TileLayout.retainedPorts,TileLayout.rowPortList]
      change (labels (.inl i)).write.length≤_ ∧ (labels (.inl i)).ValidAt _ _ _ (H.arity _) ∧ _
      rw [tag,ar]
      refine ⟨(valid _).1,(valid _).2.1,fun args=>?_⟩
      change (old (.inl j.val)).value mon low root args=TileLayout.oldEntry _ _ _ _ _ v args
      rw [eq]; exact (valid _).2.2 args
    | inr j =>
      have tag : labels (.inl i)=old (.inr j.val) := by
        change Sum.elim _ _ v=_
        rw [eq]; rfl
      have ar : H.arity (.inl i)=G.arity (.inr j.val) := by
        change (S.L.retainedPorts _ _ _ _ lr rr S.B.target v).length=(G.rightPort j.val).length
        rw [eq]; simp [TileLayout.retainedPorts,TileLayout.colPortList]
      change (labels (.inl i)).write.length≤_ ∧ (labels (.inl i)).ValidAt _ _ _ (H.arity _) ∧ _
      rw [tag,ar]
      refine ⟨(valid _).1,(valid _).2.1,fun args=>?_⟩
      change (old (.inr j.val)).value mon low root args=TileLayout.oldEntry _ _ _ _ _ v args
      rw [eq]; exact (valid _).2.2 args
  | inr i =>
    let key := (ChildShape.keyOrder G.edges a).decode i
    have bound := ssc_d1_ordered_packet_budget S key inj edges tiles bits root.left root.right root.arity (H.arity (.inr i))
    refine ⟨bound.1,bound.2,fun args=>?_⟩
    exact congrArg (freezeEntry mon (k+1) (p+1)) (ssc_d1_generated_packet_value S key mon dim coef args)

-- Prove2me | solution 1 for ssc_d1_tree_invariants
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:54.235834+00:00
-- url     : https://prove2.me/submissions/d8ae76b0-689a-40a7-bfbd-a644f209d42e

import Definitions.hex_38.hex_bb.Def_SscTreeCalls
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child


theorem solution (C b : ℕ) (I : Ssc.D1.Input) (admiss : Ssc.D1.Admissible C b I) (entry : Ssc.D1.Entry I)
    {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) {d p : ℕ} {G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f I.ell)}
    (call : Ssc.D1.TreeCall mon I entry d G p) :
    G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^d≤C*I.s ∧ 0<p ∧
      G.left+G.right≤I.left+I.right+3*(C*I.s)*d := by
  classical
  obtain ⟨_,positive,_,_,_,rootSize,_,leftComplete,rightComplete,deg⟩ := admiss
  induction call with
  | root =>
    refine ⟨⟨leftComplete,rightComplete,fun i => deg (.inl i),fun i => deg (.inr i)⟩,?_,positive,?_⟩
    · simpa [Ssc.D1.rootNetwork] using rootSize
    · simp [Ssc.D1.rootNetwork]
  | @child d G p parent P chosen passed t act z g β ih =>
    have qual : P.Quantitative I.s d := by
      unfold Ssc.D1.choosePlacement at chosen
      split at chosen
      · split at chosen
        · rename_i has
          obtain rfl := Option.some.inj chosen
          exact has.choose_spec
        · cases chosen
      · cases chosen
    let L := P.layout t act
    let v := Ssc.D1.nodePrecision P.u G.edges p t
    let hom := Ssc.D1.scalarToSample f I.ell v
    let red := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f I.ell
    let W := Ssc.D1.portWeight hom P.place t z
    let Q := L.kernelTable v W
    let H := P.sampleChild mon p t act z g β
    have roundTrip : Function.RightInverse (Ssc.D1.freezeEntry mon I.ell v) red := fun x =>
      (ssc_d1_frozen_entry mon degree I.ell v x).1
    have child := ssc_d1_lifted_child G L P.injective red (Ssc.D1.freezeEntry mon I.ell v) roundTrip W Q
      (P.leftGroup L.coord) (P.rightGroup L.coord) (P.leftPorts L.coord) (P.rightPorts L.coord) g β P.degreeBound P.valid P.packetDegree
    have small : 8*L.edgeCount g≤G.edges := qual.2.2.2.2.2 L.coord g
    have few : Fintype.card (Fin P.copies × Ssc.D1.Labels P.a 64)≤3*G.edges :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0<2^P.a)).trans qual.2.2.2.1
    have edges : G.edges≤C*I.s := (Nat.le_mul_of_pos_right _ (by positivity : 0<8^d)).trans ih.2.1
    refine ⟨qual.2.2.1 ▸ child.1,?_,?_,?_⟩
    · change L.edgeCount g*8^(d+1)≤C*I.s
      calc
        _ = (8*L.edgeCount g)*8^d := by ring
        _ ≤ G.edges*8^d := Nat.mul_le_mul_right _ small
        _ ≤ _ := ih.2.1
    · dsimp [Ssc.D1.nodePrecision]
      omega
    · have added : H.left+H.right≤G.left+G.right+Fintype.card (Fin P.copies × Ssc.D1.Labels P.a 64) := child.2.2.1
      have count := ih.2.2.2
      change H.left+H.right≤_
      rw [Nat.mul_succ]
      omega

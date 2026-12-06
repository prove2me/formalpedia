-- Prove2me | solution 1 for ssc_d1_child_on_stack
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:03.292321+00:00
-- url     : https://prove2.me/submissions/e51ff17f-feb6-4b8c-be47-e758d5a430f7

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Theorems.hex_e4.hex_86.Thm_ssc_d1_described_child

open Ssc Ssc.D1 Ssc.D1.VisitGeometry

set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

theorem solution {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral V.P.a) (hp : 0<V.precision)
    (edges : V.doc.graph.edges≤I.edges) (t : Grid V.P.a) (h : activeShift V.P.u t) (z : Fin (d+1)→Bool)
    (xs : List ℕ) (g : Fin 64) (bits : V.exponent t≤I.prec+64*I.edges*I.s) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    xs∈PointFold.choices ctx V.N t.val →
    ∃H : VisitGraph.Description I entry w mon k,
      NodeFrame.child ctx V.N t.val (WordOrder.rank z) g.val (ModeCursorTape.nums xs)=BranchSelection.node H (V.depth+1) (V.exponent t) ∧
      VisitGraph.answer H (V.exponent t)=V.childWord t h z xs g ∧ H.graph.Valid Δ ∧ 8*H.graph.edges≤V.doc.graph.edges ∧
      H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges := by
  intro ctx mem
  obtain ⟨len,small⟩ := V.selection t h xs mem
  have tiles : (2^V.P.a)^1000≤I.s := V.pass.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b,prec⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (V.positive hp t))
  rw [prec] at len small bits
  obtain ⟨H,dir,value,valid,down,verts⟩ := ssc_d1_described_child (p:=b) w mon dim (coef _) V.doc V.valid V.pass
    sound odd t h z g xs edges tiles bits len small
  have keySize : Fintype.card (ChildGeometry.Group.Key (e:=V.doc.graph.edges) (a:=V.P.a))=(ChildShape.keyOrder V.doc.graph.edges V.P.a).size := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (ChildShape.keyOrder V.doc.graph.edges V.P.a).decode).symm
  have nBound := (Nat.le_mul_of_pos_right (packetCopies V.doc.graph.edges V.P.a*4096^V.P.a) (Nat.two_pow_pos V.P.a)).trans V.volume
  have kfit : Fintype.card (ChildGeometry.Group.Key (e:=V.doc.graph.edges) (a:=V.P.a))≤3*V.doc.graph.edges := by rw [keySize]; exact nBound
  refine ⟨H,?_,?_,valid,down,verts.trans (Nat.add_le_add_left kfit _)⟩
  · unfold NodeFrame.child
    rw [V.edges,V.current,prec]
    exact congrArg (fun dir=>NodeFrame.Node.mk dir (V.depth+1) (b+1)) dir
  · unfold VisitGraph.answer Placed.childWord
    rw [prec]
    exact congrArg (fun y=>(TapeCodec.block d k (b+1)).write (RingCode.encodeTower d k mon (b+1)
      (towerTransfer (residueHom (b+1)) (wordPolynomial w) (k+1) y))) value

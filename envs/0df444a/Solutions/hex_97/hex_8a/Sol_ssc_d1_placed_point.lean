-- Prove2me | solution 1 for ssc_d1_placed_point
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:50.277425+00:00
-- url     : https://prove2.me/submissions/97f319c9-84f2-4b64-9d74-3b84f24c61dc

import Definitions.hex_fd.hex_94.Def_SscVisitBuffers
import Definitions.hex_59.hex_ce.Def_SscVisitCharges
import Theorems.hex_85.hex_f0.Thm_ssc_d1_child_on_stack

open Ssc Ssc.D1 Ssc.D1.VisitGeometry Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords Ssc.D1.NodeMoves

private theorem binaryWord {d k p} (h : 0<p) (sound : TowerFunction.Sound) (op : WordRing.Op) (w : Fin (d+1)→Bool) {a b}
    (ha : BlockWords.represents d k p a) (hb : BlockWords.represents d k p b) :
    BlockWords.represents d k p (TowerFunction.applyWord op (List.ofFn w) p (k+1) a b) := by
  cases p with
  | zero => omega
  | succ p => exact BlockWords.closed sound op w ha hb

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem solution {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (alu : BinaryMagnitude.Sound) (sound : TowerFunction.Sound) (odd : PacketWeights.Integral V.P.a)
    (hp : 0<V.precision) (edges : V.doc.graph.edges≤I.edges) (t : Grid V.P.a) (z : Fin (d+1)→Bool)
    (R B top hmax K : ℕ) (native : List Bool→List Bool→Prop) (trail : List Bool)
    (bits : V.exponent t≤I.prec+64*I.edges*I.s)
    (prior : FrameUsage.paid R V.depth trail) (height : V.depth≤top) (storage : FrameCapacity.room (GridSpace.capacity R) top≤B) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    let i := t.val
    let j := WordOrder.rank z
    let rs := GridTrace.rows ctx V.N V.raw i
    let ps := GridTrace.pairs ctx V.N V.raw i j
    GridSpace.Buffers ctx V.N V.raw R →
    (∀h : activeShift V.P.u t,
      SampleStream.value ctx.modulus (NodeFrame.v ctx V.N i) ctx.levels (NodeFrame.count ctx V.N i) (V.childWord t h z)=V.raw i j) →
    (¬activeShift V.P.u t→NodeFrame.zero ctx V.N i=V.raw i j) →
    (activeShift V.P.u t→NodeFrame.count ctx V.N i≤R ∧ prefixCount (PointFold.tiers ctx V.N i) (PointFold.budget ctx V.N i)≤hmax) →
    (∀H : VisitGraph.Description I entry w mon k,H.graph.Valid Δ → 8*H.graph.edges≤V.doc.graph.edges →
      H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges →
      ∀saved,FrameUsage.paid R (V.depth+1) saved →
      path alu ctx B native (state (NodeFrame.initial (BranchSelection.node H (V.depth+1) (V.exponent t))) saved)
        (returned ctx (VisitGraph.answer H (V.exponent t)) saved) K) →
    path alu ctx B native (state (NodeFrame.sample V.N i j rs ps) trail)
      (state (NodeFrame.sample V.N i (j+1) rs (GridTrace.pairs ctx V.N V.raw i (j+1))) trail) (VisitCharges.perPoint hmax K) := by
  intro ctx i j rs ps buffers sampled off allowed onChild
  have ht : i<2*NodeFrame.half ctx V.N := by rw [V.total]; exact ZMod.val_lt t
  have hj : j<ctx.points := by
    change WordOrder.rank z<2^(d+1)
    simpa only [WordOrder.rank,List.length_reverse,List.length_ofFn] using WordCounter.below (List.ofFn z).reverse
  have fits := (FrameUsage.ordinary (buffers.sample ht hj.le) prior height).trans storage
  rw [GridTrace.pairNext]
  classical
  by_cases act : activeShift V.P.u t
  · let child := V.childWord t act z
    let pr := NodeFrame.v ctx V.N i
    let good := BlockWords.represents d k pr
    have prec : 0<pr := V.numericPos hp t
    have width : d+1≤R := by simpa only [ctx,VisitGraph.ctx,List.length_ofFn] using buffers.dims.width
    have size (s : List Bool) (ok : good s) : s.length≤GridSpace.block R :=
      (BlockWords.length ok).le.trans (GridSpace.blockFit buffers.dims.levels width (buffers.dims.precision _ ht))
    obtain ⟨coords,price⟩ := allowed act
    have leaves (xs g) : good (child xs g) := by
      change BlockWords.represents d k (NodeFrame.v ctx V.N t.val) _
      rw [V.current]
      exact V.wordRep t act z xs g
    have run := SampleVisit.run alu ctx B native V.N i j rs ps trail K child good hj ((NodeDimensions.exactLive t).mpr act)
      (BlockWords.zero w) (fun xs _=>BlockWords.seed w _ _) (fun xs _ g=>leaves xs g)
      (fun a b ha hb=>binaryWord prec sound .add w ha hb) (fun a b ha hb=>binaryWord prec sound .mul w ha hb) fits
      (fun sum q a b=>(FrameUsage.ordinary (buffers.modes ht hj.le (size _ a) prec coords b) prior height).trans storage)
      (fun sum q xs g prod a b c e f=>(FrameUsage.ordinary (buffers.groups ht hj.le prec coords (size _ a) b c e (size _ f)) prior height).trans storage)
      (fun sum q xs g prod a b c f=>by
        obtain ⟨H,eq,ans,valid,down,verts⟩ := ssc_d1_child_on_stack V dim coef sound odd hp edges t act z xs g bits c
        have save := FrameUsage.save (buffers.groups ht hj.le prec coords (size _ a) b c g.isLt (size _ f)) prior
        have nodeEq : NodeFrame.child ctx V.N i j g.val (ModeCursorTape.nums xs)=BranchSelection.node H (V.depth+1) (V.exponent t) := eq
        have ansEq : child xs g=VisitGraph.answer H (V.exponent t) := ans.symm
        dsimp only
        rw [nodeEq,ansEq]
        exact onChild H valid down verts _ save)
    rw [←sampled act]
    exact weaken run (VisitCharges.point price)
  · have flag : NodeDimensions.active (NodeFrame.u ctx V.N) i=false := Bool.eq_false_iff.mpr (fun h=>act ((NodeDimensions.exactLive t).mp h))
    rw [←off act]
    exact weaken (@NodeMoves.again alu ctx B native _ _ trail fits (NodeCommands.inactive alu ctx V.N i j rs ps hj flag))
      (by unfold VisitCharges.perPoint; omega)

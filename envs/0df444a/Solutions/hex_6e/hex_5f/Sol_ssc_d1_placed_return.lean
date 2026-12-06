-- Prove2me | solution 1 for ssc_d1_placed_return
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:01.831564+00:00
-- url     : https://prove2.me/submissions/ff5bdff6-b8b7-4a7f-9ec4-df2627fc74ee

import Definitions.hex_fd.hex_94.Def_SscVisitBuffers
import Definitions.hex_59.hex_ce.Def_SscVisitCharges
import Theorems.hex_d4.hex_91.Thm_ssc_d1_resolved_samples
import Theorems.hex_97.hex_8a.Thm_ssc_d1_placed_point

open Ssc Ssc.D1 Ssc.D1.VisitGeometry Ssc.WordCode Ssc.WordCode.WordFunction Ssc.D1.NodeMoves

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

theorem solution {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1) (irr : Irreducible ((wordPolynomial (R:=ℤ) w).map (Int.castRingHom (ZMod 2))))
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (alu : BinaryMagnitude.Sound) (sound : TowerFunction.Sound) (odd : PacketWeights.Integral V.P.a)
    (hp : 0<V.precision) (edges : V.doc.graph.edges≤I.edges) (enough : V.doc.graph.edges*(2*2^V.P.a-1)<2^(d+1))
    (internal : cutoff<V.doc.graph.edges) (R B top hmax K : ℕ) (paid : 0<K) (native : List Bool→List Bool→Prop)
    (trail : List Bool) (prior : FrameUsage.paid R V.depth trail) (height : V.depth≤top)
    (storage : FrameCapacity.room (GridSpace.capacity R) top≤B) (bits : ∀t,V.exponent t≤I.prec+64*I.edges*I.s) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    GridSpace.Buffers ctx V.N V.raw R →
    (∀t : Grid V.P.a,activeShift V.P.u t→NodeFrame.count ctx V.N t.val≤R ∧
      prefixCount (PointFold.tiers ctx V.N t.val) (PointFold.budget ctx V.N t.val)≤hmax) →
    (∀(t : Grid V.P.a) (H : VisitGraph.Description I entry w mon k),H.graph.Valid Δ → 8*H.graph.edges≤V.doc.graph.edges →
      H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges →
      ∀saved,FrameUsage.paid R (V.depth+1) saved →
      path alu ctx B native (state (NodeFrame.initial (BranchSelection.node H (V.depth+1) (V.exponent t))) saved)
        (returned ctx (VisitGraph.answer H (V.exponent t)) saved) K) →
    path alu ctx B native (state (NodeFrame.initial V.N) trail) (returned ctx (VisitGraph.answer V.doc V.precision) trail)
      (VisitCharges.branch (2*NodeFrame.half ctx V.N) ctx.points hmax*K) := by
  intro ctx buffers rate children
  obtain ⟨samples,result⟩ := ssc_d1_resolved_samples V dim irr coef sound hp enough
  have init := (FrameUsage.ordinary (FrameUsage.entry buffers.node) prior height).trans storage
  have grid := GridTrace.grid ctx V.N V.raw alu B native trail (VisitCharges.perPoint hmax K)
    (V.edges.symm ▸ internal) init
    (fun t ht=>(FrameUsage.ordinary (buffers.row ht) prior height).trans storage)
    (fun t ht j hj=>(FrameUsage.ordinary (buffers.sample ht hj) prior height).trans storage)
    (fun i hi j hj=>by
      let t : Grid V.P.a := i
      let z := PointNumber.word (d+1) j
      have hgrid : i<2^(V.P.a+1) := hi.trans_eq V.total
      have iok : t.val=i := ZMod.val_natCast_of_lt hgrid
      have jok : WordOrder.rank z=j := PointNumber.rank hj
      have step := ssc_d1_placed_point V dim coef alu sound odd hp edges t z R B top hmax K native trail (bits t)
        prior height storage buffers (samples t z).1 (samples t z).2 (rate t) (children t)
      rw [iok,jok] at step
      exact step)
  rw [result] at grid
  exact weaken grid (VisitCharges.node paid)

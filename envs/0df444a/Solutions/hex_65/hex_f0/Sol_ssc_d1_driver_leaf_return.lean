-- Prove2me | solution 1 for ssc_d1_driver_leaf_return
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:08.661336+00:00
-- url     : https://prove2.me/submissions/39bd8885-9cec-4600-958e-d3c65d6b6d59

import Definitions.hex_bc.hex_fd.Def_SscLeafRequestTape
import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Theorems.hex_fc.hex_58.Thm_ssc_d1_machine_leaf
import Theorems.hex_4a.hex_4c.Thm_ssc_d1_record_time_budget
import Theorems.hex_6a.hex_b8.Thm_ssc_d1_leaf_block
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
attribute [local irreducible] LeafBridge.work DirectoryFrame.frame

theorem solution {states} (M : Machine states) : ∃D,∀ {d k p C A b vdeg}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) (admiss : Admissible C vdeg I) (len : I.ell=k+1)
    (G : PortNetwork (integralTower (wordPolynomial w) (k+1)))
    (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k),
    (∀i,(refs i).ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) (G.arity i)) →
    (∀i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) →
    ∀(threshold points : ℕ) (trail tag : List Bool) (B : ℕ),
    let ctx : NodeStore.Parameters := ⟨List.ofFn w,k+1,I.s,threshold,points,I.prec,NativeStack.bodyBits (encode I)⟩
    let params := packed ctx.fields
    let dir := BirthDirectory.directory G refs
    let raw := LeafRequestTape.request dir (p+1) trail
    let value := (TapeCodec.block d k (p+1)).write (RingCode.encodeTower d k mon (p+1)
      (towerTransfer (residueHom (p+1)) (wordPolynomial w) (k+1) G.value))
    2≤B → (I.s+(encode I).length+2)^b≤B → params.length≤B → raw.length≤B → tag.length≤B →
    ∃t≤B^D*2^(vertexWidth C A I.s+G.edges),(LeafBridge.machine M).Returns (B^D)
      (ListRegisterProgram.wordStore (LeafBridge.bank params raw tag)) t
      (ListRegisterProgram.wordStore (LeafBridge.bank params (ReturnStack.state 2 value trail) [false])) := by
  obtain ⟨e,execute⟩ := ssc_d1_machine_leaf M
  obtain ⟨D,bridge⟩ := LeafBridge.run M e
  refine ⟨D,?_⟩
  intro d k p C A b vdeg I entry ev w mon admiss len G refs valid correct threshold points trail tag B ctx params dir raw value large budget c r t
  have rows := allRows G refs (fun ar rec_=>VertexCall.WellFormed I ar rec_ ∧ VertexCall.exponent (originalWidth A I.s) rec_≤vertexWidth C A I.s)
    (fun i=>ssc_d1_record_time_budget C A I entry w mon _ (by have := admiss.1; omega) admiss.2.2.1 admiss.2.2.2.2.2.1 (valid i))
  have poly := ssc_d1_word_polynomial (R:=ℤ) w
  have same := ssc_d1_leaf_block mon d k (p+1) poly.2.1 (Nat.succ_pos _) (RingCode.bitVector w) (GraphRows.modCoeff w _ poly.2.2) G
  rw [←show LeafBridge.outState raw value=ReturnStack.state 2 value trail from LeafRequestTape.done_ dir _ trail value]
  apply bridge params raw tag value B _ large c r t
  intro H hB hLarge hFits
  let bank := LeafBridge.setup.code.proc.result (LeafBridge.bank params raw tag) ∘ LeafBridge.inner
  have written (i : Fin 6) : bank (LeafInstall.outer (LeafBridge.locals i))=
      (![DirectoryFrame.frame dir,NativeStack.bodyBits (encode I),List.ofFn w,natWord (k+1),natWord (p+1),natWord I.prec] : Store 6) i :=
    LeafRequestTape.writes ctx dir (p+1) trail tag i
  have tape : bank (LeafInstall.outer 0)=G.frameBits refs++[] := by
    exact (written 0).trans ((BirthDirectory.unpack G refs).trans (List.append_nil _).symm)
  obtain ⟨n,out,price,tr,h⟩ := execute I entry ev w mon p (vertexWidth C A I.s) G refs [] bank H correct rows admiss.2.1 len
    (originalEnough A I.s) (budget.trans hB) hLarge hFits tape (written 1) (written 2)
    ((congrArg List.length (written 3)).trans (lengthNat _)) ((congrArg List.length (written 4)).trans (lengthNat _))
    ((congrArg List.length (written 5)).trans (lengthNat _))
  exact ⟨n,out,price,tr,h.value.trans (congrArg (TapeCodec.block d k (p+1)).write same)⟩

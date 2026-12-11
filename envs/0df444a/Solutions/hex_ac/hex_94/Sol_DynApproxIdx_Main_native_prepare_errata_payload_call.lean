-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_errata_payload_call
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:29.738618+00:00
-- url     : https://prove2.me/submissions/3e498a4d-85ab-49ee-a8ff-d04558437fd0

import Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayloadInvoke DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem mulVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem*f.eval s.mem=_
  rw [u.1,v.1]

private theorem retainSpan {R ordered count depth : ℕ} (s : NatState) (r8 : s.mem 8=ordered)
    (r9 : s.mem 9=count) (r11 : s.mem 11=depth) (orderFit : ordered < R) (sizeFit : count < R) (depthFit : depth < R) :
    ∃ d,BEval R retain s 3 d ∧ d.mem 38=ordered ∧ d.mem 39=count ∧ d.mem 34=depth ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠38 → j≠39 → j≠34 → d.mem j=s.mem j := by
  let a:=s.put 38 ordered
  let b:=a.put 39 count
  let d:=b.put 34 depth
  have one : BEval R (.set 38 (reg 8)) s 1 a := putValue (regVal s 8 _ (by decide) r8 orderFit)
  have two : BEval R (.set 39 (reg 9)) a 1 b :=
    putValue (regVal a 9 _ (by decide) (by simpa [a,NatState.put] using r9) sizeFit)
  have three : BEval R (.set 34 (reg 11)) b 1 d :=
    putValue (regVal b 11 _ (by decide) (by simpa [b,a,NatState.put] using r11) depthFit)
  refine ⟨d,.seq one (.seq two (.seq three (.skip _))),by simp [d,b,a,NatState.put],by simp [d,b,NatState.put],
    by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v w
  simp [d,b,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]

private theorem adjustOffsets {R : ℕ} (h : Header) (s : NatState) (rFit : 4 < R) (bound : ∀ w∈h.words,w < R)
    (row : s.mem 51=h.rows) (link : s.mem 52=h.links) (vector : s.mem 53=h.vectors)
    (stride : s.mem 54=h.stride) (written : s.mem 55=h.written) :
    ∃ d,BEval R adjust s 3 d ∧ d.mem 51=rowAt h.rows h.written ∧ d.mem 52=h.links+h.written ∧
      d.mem 53=vectorAt h.vectors h.stride h.written ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠51 → j≠52 → j≠53 → d.mem j=s.mem j := by
  let a:=s.put 51 (rowAt h.rows h.written)
  let b:=a.put 52 (h.links+h.written)
  let d:=b.put 53 (vectorAt h.vectors h.stride h.written)
  have wrote (u : NatState) (eq : u.mem 55=h.written) : val R u (reg 55) h.written :=
    regVal u 55 _ (by decide) eq (bound _ (by simp [Header.words]))
  have one : BEval R (.set 51 (reg 51+4*reg 55)) s 1 a :=
    putValue (addVal (regVal s 51 _ (by decide) row (bound _ (by simp [Header.words])))
      (mulVal (⟨rfl,rFit⟩ : val R s 4 4) (wrote s written)))
  have two : BEval R (.set 52 (reg 52+reg 55)) a 1 b :=
    putValue (addVal (regVal a 52 _ (by decide) (by simpa [a,NatState.put] using link) (bound _ (by simp [Header.words])))
      (wrote a (by simpa [a,NatState.put] using written)))
  have three : BEval R (.set 53 (reg 53+reg 54*reg 55)) b 1 d :=
    putValue (addVal (regVal b 53 _ (by decide) (by simpa [b,a,NatState.put] using vector) (bound _ (by simp [Header.words])))
      (mulVal (regVal b 54 _ (by decide) (by simpa [b,a,NatState.put] using stride) (bound _ (by simp [Header.words])))
        (wrote b (by simpa [b,a,NatState.put] using written))))
  refine ⟨d,.seq one (.seq two (.seq three (.skip _))),by simp [d,b,a,NatState.put],by simp [d,b,NatState.put],
    by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v w
  simp [d,b,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]

private theorem regRange (r : ℕ) (h : r∈headerRegisters) : r < 63 := by simp [headerRegisters] at h;omega

theorem solution : NativeErrataPayloadInvoke.Spec := by
  constructor
  · intro R frame ordered count depth h s low fit pointer order size atDepth orderFit sizeFit depthFit vals stored
    obtain ⟨a,saveRank,r38,r39,r34,ai,ao,saveFrame⟩:=retainSpan s order size atDepth orderFit sizeFit depthFit
    have data : wordsAt a.mem (frame+12) h.words := by
      intro j jb
      exact (saveFrame _ (by omega) (by omega) (by omega)).trans (stored j jb)
    have base := (saveFrame 63 (by decide) (by decide) (by decide)).trans pointer
    obtain ⟨b,read,fields,baseB,bi,bo,preserve⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=12) (rs:=headerRegisters) (xs:=h.words) low (by exact fit) base rfl
      (by decide) regRange vals data
    have regs : b.mem 32=h.reference ∧ b.mem 40=h.parent ∧ b.mem 8=h.scratch ∧ b.mem 35=h.edit ∧
        b.mem 51=h.rows ∧ b.mem 52=h.links ∧ b.mem 53=h.vectors ∧ b.mem 54=h.stride ∧ b.mem 55=h.written := by
      simpa [headerRegisters,Header.words] using fields
    obtain ⟨d,advance,newRows,newLinks,newVecs,di,doo,restoreFrame⟩:=adjustOffsets (R:=R) h b (by omega) vals
      regs.2.2.2.2.1 regs.2.2.2.2.2.1 regs.2.2.2.2.2.2.1 regs.2.2.2.2.2.2.2.1 regs.2.2.2.2.2.2.2.2
    have kept (r : ℕ) (lo : r≠51) (lk : r≠52) (vs : r≠53) : d.mem r=b.mem r := restoreFrame r lo lk vs
    refine ⟨d,.seq saveRank (.seq read advance),?_,di.trans (bi.trans ai),doo.trans (bo.trans ao),?_⟩
    · exact ⟨(kept 63 (by decide) (by decide) (by decide)).trans baseB,
        (kept 38 (by decide) (by decide) (by decide)).trans ((preserve 38 (by decide)).trans r38),
        (kept 39 (by decide) (by decide) (by decide)).trans ((preserve 39 (by decide)).trans r39),
        (kept 34 (by decide) (by decide) (by decide)).trans ((preserve 34 (by decide)).trans r34),
        (kept 32 (by decide) (by decide) (by decide)).trans regs.1,
        (kept 40 (by decide) (by decide) (by decide)).trans regs.2.1,
        (kept 8 (by decide) (by decide) (by decide)).trans regs.2.2.1,
        (kept 35 (by decide) (by decide) (by decide)).trans regs.2.2.2.1,newRows,newLinks,newVecs,
        (kept 54 (by decide) (by decide) (by decide)).trans regs.2.2.2.2.2.2.2.1,
        (kept 55 (by decide) (by decide) (by decide)).trans regs.2.2.2.2.2.2.2.2⟩
    · intro j lj
      exact (restoreFrame j (by omega) (by omega) (by omega)).trans ((preserve j (fun hj=>by have := regRange j hj;omega)).trans (saveFrame j (by omega) (by omega) (by omega)))
  · have ingress : retain.room := by dsimp [retain,cmds,Cmd.room,Expr.need];decide
    have egress : adjust.room := by dsimp [adjust,cmds,Cmd.room,Expr.need];decide
    exact ⟨ingress,(native_save_and_restore_errata_call_frame.2.2 12 headerRegisters regRange).2,egress⟩

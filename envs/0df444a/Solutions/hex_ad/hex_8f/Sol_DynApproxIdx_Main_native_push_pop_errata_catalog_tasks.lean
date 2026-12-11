-- Prove2me | solution 1 for DynApproxIdx.Main.native_push_pop_errata_catalog_tasks
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:40.414039+00:00
-- url     : https://prove2.me/submissions/909685f8-ae2a-4e2d-b080-aa9b3f627737

import Definitions.hex_7b.hex_98.Def_DynApproxIdx_Main_NativeErrataTaskStackIO
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTaskStackIO DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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

private theorem fits (r : ℕ) (h : r∈fields) : r < 63 := by simp [fields] at h;omega

private theorem enterSlot {R base n frame : ℕ} (u : NatState) (regs : layout base n frame u)
    (low : 128 ≤ base) (room : slot base (n+1) < R) (frameFit : frame < R) :
    ∃ d,BEval R enter u 2 d ∧ d.mem 63=slot base n ∧ d.mem 62=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠62 → j≠63 → d.mem j=u.mem j := by
  have range : base+6*(n+1)<R := room
  let a:=u.put 62 frame
  let d:=a.put 63 (slot base n)
  have first : BEval R (.set 62 (reg 63)) u 1 a := putValue (regVal u 63 _ (by decide) regs.2.2 frameFit)
  have second : BEval R (.set 63 (reg 59+6*reg 61)) a 1 d :=
    putValue (addVal (regVal a 59 _ (by decide) (by simpa [a,NatState.put] using regs.1) (by omega))
      (mulVal (⟨rfl,by change 6 < R;omega⟩ : val R a 6 6)
        (regVal a 61 _ (by decide) (by simpa [a,NatState.put] using regs.2.1) (by omega))))
  refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,NatState.put],by simp [d,a,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

private theorem leaveSlot {R frame : ℕ} (u : NatState) (hold : u.mem 62=frame) (fit : frame < R) :
    ∃ d,BEval R leave u 1 d ∧ d.mem 63=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠63 → d.mem j=u.mem j := by
  let d:=u.put 63 frame
  have run : BEval R leave u 1 d := putValue (regVal u 62 _ (by decide) hold fit)
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ not=>by simp [d,NatState.put,Function.update_of_ne not]⟩

private theorem decTop {R n : ℕ} (s : NatState) (old : s.mem 61=n+1) (fit : n+1 < R) :
    ∃ d,BEval R (.set 61 (reg 61-1)) s 1 d ∧ d.mem 61=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠61 → d.mem j=s.mem j := by
  let d:=s.put 61 n
  have expr : val R s (reg 61-1) n := by
    refine ⟨?_,(regVal s 61 _ (by decide) old fit).2,?_⟩
    · change s.mem 61-1=n
      omega
    · change 1 < R
      omega
  exact ⟨d,putValue expr,by simp [d,NatState.put],rfl,rfl,fun _ no=>by simp [d,NatState.put,Function.update_of_ne no]⟩

private theorem incTop {R n : ℕ} (s : NatState) (old : s.mem 61=n) (fit : n+1 < R) :
    ∃ d,BEval R (incr 61) s 1 d ∧ d.mem 61=n+1 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠61 → d.mem j=s.mem j := by
  let d:=s.put 61 (n+1)
  have expr : val R s (reg 61+1) (n+1) := addVal (regVal s 61 _ (by decide) old (by omega)) ⟨rfl,by change 1 < R;omega⟩
  exact ⟨d,putValue expr,by simp [d,NatState.put],rfl,rfl,fun _ no=>by simp [d,NatState.put,Function.update_of_ne no]⟩

theorem solution : NativeErrataTaskStackIO.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R base n frame x s regs low room frameFit row words
    have nums : base+6*(n+1) < R := room
    obtain ⟨a,step,topA,ai,ao,ha⟩:=decTop (R:=R) s regs.2.1 (by omega)
    have baseA : layout base n frame a := ⟨(ha _ (by decide)).trans regs.1,topA,(ha _ (by decide)).trans regs.2.2⟩
    obtain ⟨b,sw,b63,b62,bi,bo,hb⟩:=enterSlot a baseA low room frameFit
    have atSlot : wordsAt b.mem (slot base n) x.words := by
      intro j jb
      have far : 128 ≤ slot base n+j := by unfold slot;omega
      exact (hb _ (by omega) (by omega)).trans ((ha _ (by omega)).trans (row j jb))
    obtain ⟨c,body,read,_,ci,co,hc⟩:=restoreControls
      (R:=R) (frame:=slot base n) (k:=0) (rs:=fields) (xs:=x.words)
      (by unfold slot;omega) (by change base+6*n+0+6 < R;omega) b63 rfl (by decide) fits words (by simpa using atSlot)
    obtain ⟨d,close,baseD,di,doo,hd⟩:=leaveSlot c ((hc 62 (by decide)).trans b62) frameFit
    have pb : d.mem 59=base := (hd _ (by decide)).trans ((hc _ (by decide)).trans ((hb _ (by decide) (by decide)).trans baseA.1))
    have pt : d.mem 61=n := (hd _ (by decide)).trans ((hc _ (by decide)).trans ((hb _ (by decide) (by decide)).trans topA))
    have finalFields : fields.map d.mem=x.words := by
      rw [←read]
      exact List.map_congr_left (fun j hj=>hd j (by have := fits j hj;omega))
    refine ⟨d,.seq step (.seq sw (.seq body close)),⟨pb,pt,baseD⟩,finalFields,di.trans (ci.trans (bi.trans ai)),
      doo.trans (co.trans (bo.trans ao)),?_⟩
    intro j allowed
    have out : j∉fields ∧ j≠61 ∧ j≠62 ∧ j≠63 := by
      simp [fields,controls] at allowed ⊢
      tauto
    exact (hd j out.2.2.2).trans ((hc j out.1).trans ((hb j out.2.2.1 out.2.2.2).trans (ha j out.2.1)))
  · intro R base n frame x s regs low room frameFit row words
    have nums : base+6*(n+1) < R := room
    obtain ⟨a,sw,a63,a62,ai,ao,ha⟩:=enterSlot s regs low room frameFit
    have initial : fields.map a.mem=x.words := by
      rw [←row]
      exact List.map_congr_left (fun j hj=>ha j (by simp [fields] at hj;omega) (by have := fits j hj;omega))
    have vals (j : ℕ) (onList : j∈fields) : j < 63 ∧ a.mem j < R := by
      refine ⟨fits j onList,words _ ?_⟩
      rw [←initial]
      exact List.mem_map.mpr ⟨j,onList,rfl⟩
    obtain ⟨b,body,stored,_,bi,bo,hb⟩:=native_save_and_restore_errata_call_frame.1 R (slot base n) 0 fields a
      (by unfold slot;omega) (by change base+6*n+0+6 < R;omega) a63 vals
    rw [initial,Nat.add_zero] at stored
    have frameB (j : ℕ) (lowReg : j < 128) : b.mem j=a.mem j := hb _ (Or.inl (by unfold slot;omega))
    obtain ⟨c,close,c63,ci,co,hc⟩:=leaveSlot b ((frameB 62 (by decide)).trans a62) frameFit
    have countC : c.mem 61=n := (hc 61 (by decide)).trans ((frameB 61 (by decide)).trans ((ha _ (by decide) (by decide)).trans regs.2.1))
    obtain ⟨d,step,d61,di,doo,hd⟩:=incTop (R:=R) c countC (by omega)
    have d59 : d.mem 59=base := (hd 59 (by decide)).trans ((hc 59 (by decide)).trans
      ((frameB 59 (by decide)).trans ((ha _ (by decide) (by decide)).trans regs.1)))
    have d63 : d.mem 63=frame := (hd 63 (by decide)).trans c63
    refine ⟨d,.seq sw (.seq body (.seq close step)),⟨d59,d61,d63⟩,?_,di.trans (ci.trans (bi.trans ai)),
      doo.trans (co.trans (bo.trans ao)),?_⟩
    · intro j jb
      have far : 128 ≤ slot base n+j := by unfold slot;omega
      exact (hd _ (by omega)).trans ((hc _ (by omega)).trans (stored j jb))
    · intro j ne61 ne62 out
      by_cases last : j=63
      · subst j
        exact d63.trans regs.2.2.symm
      · have clear : j < slot base n+0 ∨ slot base n+0+fields.length ≤ j := by
          change j < base+6*n ∨ base+6*(n+1) ≤ j at out
          change j < base+6*n+0 ∨ base+6*n+0+6 ≤ j
          omega
        exact (hd j ne61).trans ((hc j last).trans ((hb j clear).trans (ha j ne62 last)))
  · have entry : enter.room := by dsimp [enter,cmds,Cmd.room,Expr.need];decide
    have exitSlot : leave.room := by dsimp [leave,Cmd.room,Expr.need];decide
    have decrement : (Cmd.set 61 (reg 61-1)).room := by dsimp [Cmd.room,Expr.need];decide
    have increment : (incr 61).room := by dsimp [incr,Cmd.room,Expr.need];decide
    obtain ⟨saveRoom,restoreRoom⟩:=native_save_and_restore_errata_call_frame.2.2 0 fields fits
    exact ⟨⟨decrement,entry,restoreRoom,exitSlot⟩,⟨entry,saveRoom,exitSlot,increment⟩⟩

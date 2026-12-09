-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_anchor_lookup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:44:54.594426+00:00
-- url     : https://prove2.me/submissions/aadf7b2e-9214-44fa-a926-9f47f4cbe011

import Definitions.hex_a7.hex_19.Def_DynApproxIdx_Main_MeasuredAnchorRAMLookup
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def Frame (s t : NatState) := s.input=t.input ∧ s.output=t.output ∧ ∀ i,i≠50 → i≠51 → i≠52 → t.mem i=s.mem i
private theorem reflex (s : NatState) : Frame s s := ⟨rfl,rfl,by simp⟩
private theorem frame_trans {s t u : NatState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,fun i h j k=>(b.2.2 i h j k).trans (a.2.2 i h j k)⟩
private theorem wrote (s : NatState) (x v : ℕ) (loc : x=50 ∨ x=51 ∨ x=52) : Frame s (s.put x v) := by
  refine ⟨rfl,rfl,?_⟩;intro i n a b
  simp [NatState.put,Function.update_of_ne (by omega : i≠x)]
private theorem high {s t : NatState} (frame : Frame s t) {i : ℕ} (big : 128 ≤ i) : t.mem i=s.mem i := frame.2.2 i (by omega) (by omega) (by omega)

private theorem head {R m p} (t : Tree) (g : stored R m p t) :
    128 ≤ p ∧ p+8<R ∧ ∀ a,m (p+5+a.field)=weight a t ∧ weight a t<R := by cases t <;> exact g.1

private theorem transfer (R : ℕ) (m m' : ℕ→ℕ) (t : Tree) (p : ℕ) (g : stored R m p t)
    (eq : ∀ i,128 ≤ i → m' i=m i) : stored R m' p t := by
  induction t generalizing p with
  | leaf a=>
    obtain ⟨⟨lo,cap,total⟩,tag,fst,snd,below,below'⟩:=g
    refine ⟨⟨lo,cap,?_⟩,?_,?_,?_,below,below'⟩
    · intro axis;rw [eq _ (by omega)];exact total axis
    · rw [eq _ lo,tag]
    · rw [eq _ (by omega),fst]
    · rw [eq _ (by omega),snd]
  | fork a b ia ib=>
    obtain ⟨⟨lo,cap,total⟩,tag,parts,l,r⟩:=g
    refine ⟨⟨lo,cap,?_⟩,?_,?_,?_,?_⟩
    · intro axis;rw [eq _ (by omega)];exact total axis
    · rw [eq _ lo,tag]
    · intro axis;rw [eq _ (by omega),parts]
    · rw [eq _ (by omega)];exact ia _ l
    · rw [eq _ (by omega)];exact ib _ r

private theorem read_field (s : NatState) {d R p val : ℕ} (pr : s.mem 50=p) (big : 128 ≤ p) (pf : p<R)
    (off : d<R) (value : s.mem (p+d)=val) (below : val<R) :
    (field d).small R s.mem ∧ (field d).eval s.mem=val := by
  simp [field,Expr.small,Expr.eval,Op.nat,Outside,pr,value];omega

private theorem setting {s : NatState} {r R v : ℕ} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set fit
private theorem field_bounded (a : Axis) : a.field ≤ 3 := by cases a <;> decide

private theorem traverse (axis tally : Axis) (R : ℕ) (t : Tree) (s : NatState) (p q off : ℕ) (heap : stored R s.mem p t)
    (pt : s.mem 50=p) (key : s.mem 51=q) (base : s.mem 52=off) (qfit : q<R) (fit : off+weight tally t<R) :
    let target:=choose axis tally off q t
    ∃ n out, BEval R (path axis tally) s n out ∧ n ≤ 5*height t+1 ∧ Frame s out ∧
      out.mem 51=target.residual ∧ out.mem 52=target.skipped ∧
      stored R out.mem (out.mem 50) (.leaf target.item) := by
  induction t generalizing s p q off with
  | leaf item=>
    have bounds:=head _ heap
    have tag : s.mem (p+0)=0 := by simpa using heap.2.1
    have z:=read_field (R:=R) s pt bounds.1 (by omega) (by omega) tag (by omega)
    have stop : BEval R (path axis tally) s 1 s := .stop ⟨by change 0<R;omega,z.1⟩ (by change (field 0).eval s.mem ≤ 0;rw [z.2])
    exact ⟨_,s,stop,by simp [height],reflex _,key,base,by simpa only [pt,choose] using heap⟩
  | fork a b ia ib=>
    have H:=head _ heap
    obtain ⟨_,tag,props,ls,rs⟩:=heap
    have L:=head a ls
    have right:=head b rs
    have look:=read_field (R:=R) s pt H.1 (by omega) (by omega) (show s.mem (p+0)=1 by simpa using tag) (by omega)
    have leftVal (t : Axis) :=read_field (R:=R) s pt H.1 (by omega) (by have:=field_bounded t;omega) (props t) (L.2.2 t).2
    have kc : (reg 51).small R s.mem := by simp [Expr.small,Outside,key,qfit]
    have loopTest : (Expr.lit 0).small R s.mem ∧ (field 0).small R s.mem := ⟨by change 0<R;omega,look.1⟩
    have loopTrue : (Expr.lit 0).eval s.mem < (field 0).eval s.mem := by change 0<(field 0).eval s.mem;rw [look.2];decide
    have checked : (reg 51).small R s.mem ∧ (field axis.field).small R s.mem := ⟨kc,(leftVal axis).1⟩
    change off+(weight tally a+weight tally b)<R at fit
    by_cases hit : q<weight axis a
    · let u:=s.put 50 (s.mem (p+4))
      have frame:=wrote s 50 (s.mem (p+4)) (by simp)
      have ptr:=read_field (R:=R) s pt H.1 (by omega) (by omega) (show s.mem (p+4)=_ from rfl) (by omega : s.mem (p+4)<R)
      have descend : BEval R leftChild s 1 u := setting ptr.1 ptr.2
      have lt : (reg 51).eval s.mem < (field axis.field).eval s.mem := by rw [(leftVal axis).2];simpa [Expr.eval,key] using hit
      obtain ⟨n,out,trace,cost,safe,qend,offend,leaf⟩:=ia u (s.mem (p+4)) q off
        (transfer R s.mem u.mem a _ ls (fun i hi=>high frame hi)) (by simp [u,NatState.put])
        (by simp [u,NatState.put,key]) (by simp [u,NatState.put,base]) qfit (by omega)
      have doRun : BEval R (path axis tally) s (1+(1+1)+n) out := .more loopTest loopTrue (.yes checked lt descend) trace
      simp only [choose,if_pos hit]
      exact ⟨_,out,doRun,by simp [height];omega,frame_trans frame safe,qend,offend,leaf⟩
    · let u:=s.put 51 (q-weight axis a)
      let v:=u.put 52 (off+weight tally a)
      let w:=v.put 50 (s.mem (p+5))
      have fu:=wrote s 51 (q-weight axis a) (by simp)
      have fv:=wrote u 52 (off+weight tally a) (by simp)
      have fw:=wrote v 50 (s.mem (p+5)) (by simp)
      have f:=frame_trans (frame_trans fu fv) fw
      have cut : BEval R (.set 51 (reg 51-field axis.field)) s 1 u := setting ⟨kc,(leftVal axis).1⟩
        (by change s.mem 51-(field axis.field).eval s.mem=q-weight axis a;rw [key,(leftVal axis).2])
      have up : u.mem 50=p := by simp [u,NatState.put,pt]
      have vu : u.mem 52=off := by simp [u,NatState.put,base]
      have cache := read_field (R:=R) u up H.1 (by omega) (by have:=field_bounded tally;omega)
        ((high fu (by omega : 128 ≤ p+tally.field)).trans (props tally)) (L.2.2 tally).2
      have tallyStep : BEval R (.set 52 (reg 52+field tally.field)) u 1 v := setting
        ⟨by simp [Expr.small,Outside,vu];omega,cache.1⟩ (by change u.mem 52+(field tally.field).eval u.mem=_;rw [vu,cache.2])
      have vp : v.mem 50=p := by simp [v,u,NatState.put,pt]
      have next:=read_field (R:=R) v vp H.1 (by omega) (by omega) (high (frame_trans fu fv) (by omega : 128 ≤ p+5)) (by omega : s.mem (p+5)<R)
      have move : BEval R (.set 50 (field 5)) v 1 w := setting next.1 next.2
      have ge : (field axis.field).eval s.mem  ≤  (reg 51).eval s.mem := by rw [(leftVal axis).2];change _ ≤ s.mem 51;omega
      obtain ⟨n,out,trace,cost,safe,qend,offend,leaf⟩:=ib w (s.mem (p+5)) (q-weight axis a) (off+weight tally a)
        (transfer R s.mem w.mem b _ rs (fun i hi=>high f hi)) (by simp [w,NatState.put])
        (by simp [w,v,u,NatState.put]) (by simp [w,v,NatState.put]) (by omega) (by omega)
      have doRun : BEval R (path axis tally) s (1+(1+(1+(1+1)))+n) out :=
        .more loopTest loopTrue (.no checked ge (.seq cut (.seq tallyStep move))) trace
      simp only [choose,if_neg hit]
      exact ⟨_,out,doRun,by simp [height];omega,frame_trans f safe,qend,offend,leaf⟩

private theorem native_route (axis tally : Axis) (t : Tree) (σ w : ℕ) (s : NatState) (p q : ℕ)
    (heap : stored (cap σ) s.mem p t) (ptr : s.mem 50=p) (key : s.mem 51=q) (fit : q<cap σ)
    (wide : (8*((program axis tally).degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc)
    (code : At P pc ((program axis tally).emit.code pc)) (start : Matches s (view c)) :
    let target:=choose axis tally 0 q t
    ∃ steps,steps ≤ ((program axis tally).emit.size+2)*(5*height t+2) ∧
      let out:=run P ω c steps
      out.pc=pc+(program axis tally).emit.size ∧ (out.mem 51).toNat=target.residual ∧
      (out.mem 52).toNat=target.skipped ∧ stored (cap σ) (fun j=>(out.mem j).toNat) (out.mem 50).toNat (.leaf target.item) ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
      (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos := by
  intro target
  let u:=s.put 52 0
  have fr:=wrote s 52 0 (by simp)
  have capPos:=head t heap
  have placed:=transfer _ s.mem u.mem t p heap (fun i hi=>high fr hi)
  obtain ⟨n,d,run,cost,f,remain,off,leaf⟩:=traverse axis tally (cap σ) t u p q 0 placed
    (by simp [u,NatState.put,ptr]) (by simp [u,NatState.put,key]) (by simp [u,NatState.put]) fit (by simpa using (capPos.2.2 tally).2)
  have exec : BEval (cap σ) (program axis tally) s (1+n) d :=
    .seq (show BEval (cap σ) (.set 52 0) s 1 u from .set (by change 0<cap σ;omega)) run
  have room : (program axis tally).room := by
    cases axis <;> cases tally <;> unfold program path leftChild rightChild field <;> dsimp [Cmd.room,Expr.need,Axis.field] <;> decide
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ room σ w wide s d (1+n) exec P ω pc c entry code start
  have frame:=frame_trans fr f
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ (by omega)),finish,?_,?_,?_,?_,?_,?_,fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
  · exact (matched.mem 51 (Or.inl (by decide))).trans remain
  · exact (matched.mem 52 (Or.inl (by decide))).trans off
  · change stored (cap σ) (fun i=>((DynBrooks.run P ω c steps).mem i).toNat) ((DynBrooks.run P ω c steps).mem 50).toNat (.leaf target.item)
    have hp : ((DynBrooks.run P ω c steps).mem 50).toNat=d.mem 50 := matched.mem 50 (Or.inl (by decide))
    rw [hp];exact transfer _ _ _ _ _ leaf (fun i hi=>matched.mem i (Or.inr hi))
  · exact matched.input.trans (frame.1.symm.trans start.input.symm)
  · exact matched.output.trans (frame.2.1.symm.trans start.output.symm)
  · intro j ext h k l;apply BitVec.eq_of_toNat_eq
    exact (matched.mem j ext).trans ((frame.2.2 j h k l).trans (start.mem j ext).symm)

private theorem row_aggregates {h : ℕ} {t : IndexedAnchorRows.RowTree} (g : MeasuredSequence.Good IndexedAnchorRows.operations h t) :
    weight .rows (encode rowPayload t)=t.count ∧ weight .letters (encode rowPayload t)=t.measure ∧ height (encode rowPayload t)≤2*h := by
  induction g with
  | leaf e=>simp [encode,MeasuredSequence.tip,rowPayload,IndexedAnchorRows.operations,weight,height,MeasuredSequence.Tree.count,MeasuredSequence.Tree.measure]
  | @two h a b ga gb ia ib=>
    change (weight .rows (encode rowPayload a)+weight .rows (encode rowPayload b)=a.count+b.count) ∧
      _+_=a.measure+b.measure ∧ _
    refine ⟨by rw [ia.1,ib.1],by rw [ia.2.1,ib.2.1],?_⟩
    change 1+max (height (encode rowPayload a)) (height (encode rowPayload b))≤2*(h+1);omega
  | @three h a b c ga gb gc ia ib ic=>
    change _+(_+_)=a.count+b.count+c.count ∧ _+(_+_)=a.measure+b.measure+c.measure ∧ _
    refine ⟨by rw [ia.1,ib.1,ic.1,Nat.add_assoc],by rw [ia.2.1,ib.2.1,ic.2.1,Nat.add_assoc],?_⟩
    change 1+max (height (encode rowPayload a)) (1+max (height (encode rowPayload b)) (height (encode rowPayload c)))≤2*(h+1);omega

private theorem gap_aggregates {h : ℕ} {t : FrozenAnchorCoordinates.Node} (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations h t) :
    weight .rows (encode gapPayload t)=t.count ∧ weight .letters (encode gapPayload t)=t.measure.1 ∧ weight .live (encode gapPayload t)=t.measure.2 ∧
    height (encode gapPayload t)≤2*h := by
  induction g with
  | leaf e=>simp [encode,MeasuredSequence.tip,gapPayload,FrozenAnchorCoordinates.operations,weight,height,MeasuredSequence.Tree.count,MeasuredSequence.Tree.measure]
  | @two h a b ga gb ia ib=>
    change _+_=a.count+b.count ∧ _+_=a.measure.1+b.measure.1 ∧ _+_=a.measure.2+b.measure.2 ∧ _
    refine ⟨by rw [ia.1,ib.1],by rw [ia.2.1,ib.2.1],by rw [ia.2.2.1,ib.2.2.1],?_⟩
    change 1+max (height (encode gapPayload a)) (height (encode gapPayload b))≤2*(h+1);omega
  | @three h a b c ga gb gc ia ib ic=>
    change _+(_+_)=a.count+b.count+c.count ∧ _+(_+_)=a.measure.1+b.measure.1+c.measure.1 ∧ _+(_+_)=a.measure.2+b.measure.2+c.measure.2 ∧ _
    refine ⟨by rw [ia.1,ib.1,ic.1,Nat.add_assoc],by rw [ia.2.1,ib.2.1,ic.2.1,Nat.add_assoc],by rw [ia.2.2.1,ib.2.2.1,ic.2.2.1,Nat.add_assoc],?_⟩
    change 1+max (height (encode gapPayload a)) (1+max (height (encode gapPayload b)) (height (encode gapPayload c)))≤2*(h+1);omega

private theorem actual_row {h : ℕ} {t : IndexedAnchorRows.RowTree} (g : MeasuredSequence.Good IndexedAnchorRows.operations h t) (off q : ℕ) :
    let a:=choose .rows .letters off q (encode rowPayload t)
    (a.skipped,a.item.first,a.item.second)=(IndexedAnchorRows.lookup off q t).1 := by
  induction g generalizing off q with
  | leaf e=>rfl
  | @two h a b ga gb ia ib=>
    have a1:=row_aggregates ga
    simp only [MeasuredSequence.pair,encode,choose,IndexedAnchorRows.lookup,a1.1,a1.2.1]
    split <;> first | exact ia .. | exact ib ..
  | @three h a b c ga gb gc ia ib ic=>
    have a1:=row_aggregates ga
    have b1:=row_aggregates gb
    simp only [MeasuredSequence.triple,encode,choose,IndexedAnchorRows.lookup,a1.1,a1.2.1,b1.1,b1.2.1]
    by_cases small : q<a.count
    · simp [small,ia]
    · have cross : q-a.count<b.count ↔ q<a.count+b.count := by omega
      simp only [if_neg small,cross]
      by_cases mid : q<a.count+b.count
      · simp only [if_pos mid];exact ib ..
      · simp only [if_neg mid,Nat.sub_sub];exact ic ..

private theorem actual_gap {h : ℕ} {t : FrozenAnchorCoordinates.Node} (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations h t) (off q : ℕ) :
    let a:=choose .rows .letters off q (encode gapPayload t)
    (a.skipped+a.item.letters,decide (a.item.live=1))=(FrozenAnchorCoordinates.readTree off q t).1 := by
  induction g generalizing off q with
  | leaf e=>cases e with | mk d b=>cases b <;> rfl
  | @two h a b ga gb ia ib=>
    have a1:=gap_aggregates ga
    simp only [MeasuredSequence.pair,encode,choose,FrozenAnchorCoordinates.readTree,a1.1,a1.2.1]
    split <;> first | exact ia .. | exact ib ..
  | @three h a b c ga gb gc ia ib ic=>
    have a1:=gap_aggregates ga
    have b1:=gap_aggregates gb
    simp only [MeasuredSequence.triple,encode,choose,FrozenAnchorCoordinates.readTree,a1.1,a1.2.1,b1.1,b1.2.1]
    by_cases small : q<a.count
    · simp [small,ia]
    · have cross : q-a.count<b.count ↔ q<a.count+b.count := by omega
      simp only [if_neg small,cross]
      by_cases mid : q<a.count+b.count
      · simp only [if_pos mid];exact ib ..
      · simp only [if_neg mid,Nat.sub_sub];exact ic ..

private theorem weight_lists (x : Axis) (t : Tree) : total x (contents t)=weight x t := by
  induction t with
  | leaf e=>simp [contents,total]
  | fork a b ia ib=>change total x (contents a++contents b)=weight x a+weight x b;simpa [total] using congrArg₂ (·+·) ia ib

private theorem picked (axis tally : Axis) (t : Tree) (off q : ℕ) (valid : q<weight axis t) :
    let r:=choose axis tally off q t
    ∃ front back, contents t=front++r.item::back ∧ r.skipped=off+total tally front ∧
      q=total axis front+r.residual ∧ r.residual<weight axis (.leaf r.item) := by
  induction t generalizing off q with
  | leaf x=>exact ⟨[],[],rfl,by simp [choose,total],by simp [choose,total],valid⟩
  | fork a b ia ib=>
    change q<weight axis a+weight axis b at valid
    by_cases small : q<weight axis a
    · obtain ⟨f,s,eq,num,count,tip⟩:=ia off q small
      simp only [choose,if_pos small]
      refine ⟨f,s++contents b,?_,num,count,tip⟩
      change contents a++contents b=_;rw [eq];simp [List.append_assoc]
    · have value : q-weight axis a<weight axis b := by omega
      obtain ⟨f,s,eq,num,count,tip⟩:=ib (off+weight tally a) (q-weight axis a) value
      simp only [choose,if_neg small]
      refine ⟨contents a++f,s,?_,?_,?_,tip⟩
      · change contents a++contents b=_;rw [eq];simp [List.append_assoc]
      · have tail : total tally (contents a++f)=weight tally a+total tally f := by simpa [total] using congrArg (·+total tally f) (weight_lists tally a)
        rw [num,tail,Nat.add_assoc]
      · have tail : total axis (contents a++f)=weight axis a+total axis f := by simpa [total] using congrArg (·+total axis f) (weight_lists axis a)
        rw [tail];omega

set_option maxHeartbeats 1000000 in
theorem solution (axis tally : Axis) :
    (∀ (t : Tree) (σ w : ℕ) (s : NatState) (p q : ℕ), stored (cap σ) s.mem p t → s.mem 50=p → s.mem 51=q → q<cap σ →
      (8*((program axis tally).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((program axis tally).emit.code pc) → Matches s (view c) →
        let target:=choose axis tally 0 q t
        ∃ steps,steps ≤ ((program axis tally).emit.size+2)*(5*height t+2) ∧
          let out:=run P ω c steps
          out.pc=pc+(program axis tally).emit.size ∧ (out.mem 51).toNat=target.residual ∧
          (out.mem 52).toNat=target.skipped ∧ stored (cap σ) (fun j=>(out.mem j).toNat) (out.mem 50).toNat (.leaf target.item) ∧
          out.input=c.input ∧ out.output=c.output ∧ (∀ j,Outside 64 j → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    (∀ (t : Tree) (q : ℕ),q<weight axis t →
      let r:=choose axis tally 0 q t
      ∃ front back,contents t=front++r.item::back ∧ r.skipped=total tally front ∧ q=total axis front+r.residual ∧ r.residual<weight axis (.leaf r.item)) ∧
    (∀ (h : ℕ) (t : IndexedAnchorRows.RowTree),MeasuredSequence.Good IndexedAnchorRows.operations h t →
      height (encode rowPayload t) ≤ 2*h ∧ ∀ off q,let r:=choose .rows .letters off q (encode rowPayload t)
        (r.skipped,r.item.first,r.item.second)=(IndexedAnchorRows.lookup off q t).1) ∧
    ∀ (h : ℕ) (t : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations h t →
      height (encode gapPayload t) ≤ 2*h ∧ ∀ off q,let r:=choose .rows .letters off q (encode gapPayload t)
        (r.skipped+r.item.letters,decide (r.item.live=1))=(FrozenAnchorCoordinates.readTree off q t).1 := by
  refine ⟨native_route axis tally,?_,fun _ _ g=>⟨(row_aggregates g).2.2,actual_row g⟩,fun _ _ g=>⟨(gap_aggregates g).2.2.2,actual_gap g⟩⟩
  intro t q valid
  simpa only [Nat.zero_add] using picked axis tally t 0 q valid

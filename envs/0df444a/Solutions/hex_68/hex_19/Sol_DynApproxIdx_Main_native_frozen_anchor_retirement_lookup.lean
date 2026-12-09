-- Prove2me | solution 1 for DynApproxIdx.Main.native_frozen_anchor_retirement_lookup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:05:12.536116+00:00
-- url     : https://prove2.me/submissions/bd3675cf-5085-4434-92a4-a2baabc5abf2

import Definitions.hex_44.hex_86.Def_DynApproxIdx_Main_MeasuredAnchorRetirementSearch
import Theorems.hex_a4.hex_fb.Thm_DynApproxIdx_Main_frozen_anchor_deletion_directory
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.MeasuredAnchorRetirementSearch
open DynApproxIdx.Main.SignatureArena (cell pointer)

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

private theorem weight_lists (x : Axis) (t : Tree) : total x (contents t)=weight x t := by
  induction t with
  | leaf e=>simp [contents,total]
  | fork a b ia ib=>change total x (contents a++contents b)=weight x a+weight x b;simpa [total] using congrArg₂ (·+·) ia ib

private def massPrefix (a : Axis) (xs : List Payload) (n : ℕ) := total a (xs.take n)

private theorem add_total (a : Axis) (xs ys : List Payload) : total a (xs++ys)=total a xs+total a ys := by simp [total]

private theorem prefix_mono (a : Axis) (xs : List Payload) (i j : ℕ) (le : i ≤ j) :
    massPrefix a xs i ≤ massPrefix a xs j := by
  induction xs generalizing i j with
  | nil=>simp [massPrefix,total]
  | cons x xs ih=>
    cases i with
    | zero=>simp [massPrefix,total]
    | succ i=>
      cases j with
      | zero=>omega
      | succ j=>
        have h:=ih i j (by omega)
        simpa [massPrefix,total] using Nat.add_le_add_left h (weight a (.leaf x))

private theorem prefix_step (a : Axis) (xs : List Payload) (i : ℕ) (valid : i<xs.length) :
    massPrefix a xs (i+1)=massPrefix a xs i +weight a (.leaf xs[i]) := by
  rw [massPrefix,massPrefix,List.take_succ_eq_append_getElem valid,add_total];simp [total]

private theorem prefix_all (a : Axis) (xs : List Payload) : massPrefix a xs xs.length=total a xs := by simp [massPrefix]

private theorem prefix_rows (xs : List Payload) (i : ℕ) (hi : i ≤ xs.length) : massPrefix .rows xs i=i := by
  simp [massPrefix,total,weight,Nat.min_eq_left hi]

private theorem partitioned (axis : Axis) (t : Tree) (q : ℕ) (valid : q<weight axis t) :
    ∃ (f b : List Payload) (x : Payload),contents t=f++x::b ∧
      total axis f ≤ q ∧ q<total axis f+weight axis (.leaf x) ∧
      ∀ tally off,let r:=choose axis tally off q t
        r.item=x ∧ r.skipped=off+total tally f := by
  induction t generalizing q with
  | leaf x=>exact ⟨[],[],x,rfl,by simp [total],by simpa [total] using valid,fun _ _=>⟨rfl,by simp [choose,total]⟩⟩
  | fork a b ia ib=>
    change q<weight axis a+weight axis b at valid
    by_cases small : q<weight axis a
    · obtain ⟨f,s,x,eq,num,tip,data⟩:=ia q small
      refine ⟨f,s++contents b,x,?_,num,tip,?_⟩
      · change contents a++contents b=_;rw [eq];simp [List.append_assoc]
      · intro tally off;simp only [choose,if_pos small];exact data tally off
    · obtain ⟨f,s,x,eq,num,tip,data⟩:=ib (q-weight axis a) (by omega)
      have val (tally : Axis) : total tally (contents a++f)=weight tally a+total tally f := by rw [add_total,weight_lists]
      refine ⟨contents a++f,s,x,?_,by rw [val];omega,by rw [val];omega,?_⟩
      · change contents a++contents b=_;rw [eq];simp [List.append_assoc]
      · intro tally off;simp only [choose,if_neg small,val]
        obtain ⟨v,n⟩:=data tally (off+weight tally a)
        exact ⟨v,by rw [n,Nat.add_assoc]⟩

private theorem chosen (axis : Axis) (t : Tree) (q : ℕ) (valid : q<weight axis t) :
    ∃ (i : ℕ) (hi : i<(contents t).length),massPrefix axis (contents t) i ≤ q ∧ q < massPrefix axis (contents t) (i+1) ∧
      ∀ tally off,let z:=choose axis tally off q t
        z.item=(contents t)[i] ∧ z.skipped=off+massPrefix tally (contents t) i := by
  obtain ⟨f,b,x,eq,lo,up,data⟩:=partitioned axis t q valid
  have ht : f.length<(contents t).length := by simp [eq]
  have atI : (contents t)[f.length]=x := by simp [eq]
  have pre (dim : Axis) : massPrefix dim (contents t) f.length=total dim f := by simp [massPrefix,eq]
  refine ⟨f.length,ht,by rwa [pre],?_,?_⟩
  · rw [prefix_step _ _ _ ht,pre,atI];exact up
  · intro tally off;rw [pre,atI];exact data tally off

private theorem row_at (t : Tree) (i : ℕ) (hi : i<(contents t).length) :
    centerOf t i=massPrefix .letters (contents t) (i+1) := by
  have count : (contents t).length=weight .rows t := by simpa [total,weight] using weight_lists .rows t
  obtain ⟨j,hj,b1,b2,info⟩:=chosen .rows t i (by omega)
  rw [prefix_rows _ _ (by omega)] at b1
  rw [prefix_rows _ _ (by omega)] at b2
  obtain rfl : j=i := by omega
  obtain ⟨val,data⟩:=info .letters 0
  rw [centerOf,val,data,prefix_step _ _ _ hj,Nat.zero_add];rfl

private def Hit (xs : List Payload) (center i : ℕ) :=
  ∃ h : i<xs.length,massPrefix .letters xs (i+1)=center ∧ xs[i].live=1

private theorem answer_iff (t : Tree) (center id : ℕ) (bits : ∀ x∈contents t,x.live ≤ 1) :
    findId t center=some id ↔ Hit (contents t) center id ∧ ∀ j,Hit (contents t) center j → id ≤ j := by
  have totalAt (a : Axis) : massPrefix a (contents t) (contents t).length=weight a t := (prefix_all a (contents t)).trans (weight_lists a t)
  by_cases exceeded : weight .letters t<center
  · simp only [findId,if_pos exceeded,reduceCtorEq,false_iff,not_and]
    intro h;obtain ⟨i,p,_⟩:=h
    have order:=prefix_mono .letters (contents t) (id+1) (contents t).length (by omega)
    rw [totalAt] at order;change massPrefix .letters (contents t) (id+1)=center at p;omega
  · have cut : ∃ start,start ≤ (contents t).length ∧ beforeLive t center=massPrefix .live (contents t) start ∧
        ∀ j,j<(contents t).length → (center ≤ massPrefix .letters (contents t) (j+1) ↔ start ≤ j) := by
      by_cases pos : 0<center
      · obtain ⟨i,hi,c1,c2,info⟩:=chosen .letters t (center-1) (by omega)
        refine ⟨i,by omega,?_,?_⟩
        · simp only [beforeLive,if_pos pos,(info .live 0).2,Nat.zero_add]
        · intro j hj;constructor
          · intro atLeast;by_contra before
            have m:=prefix_mono .letters (contents t) (j+1) i (by omega)
            change massPrefix .letters (contents t) i ≤ center-1 at c1;omega
          · intro after;have m:=prefix_mono .letters (contents t) (i+1) (j+1) (by omega)
            change center-1 < massPrefix .letters (contents t) (i+1) at c2;omega
      · refine ⟨0,Nat.zero_le _,by simp [beforeLive,pos,massPrefix,total],fun j _=>by omega⟩
    obtain ⟨k,hk,pre,cut⟩:=cut
    let n:=beforeLive t center
    by_cases remaining : n<weight .live t
    · obtain ⟨i,hi,b1,b2,info⟩:=chosen .live t n remaining
      have index : candidate t n=i := by simp [candidate,(info .rows 0).2,prefix_rows _ _ hi.le]
      change massPrefix .live (contents t) i ≤ n at b1
      change n < massPrefix .live (contents t) (i+1) at b2
      have first : k ≤ i := by
        by_contra small
        have m:=prefix_mono .live (contents t) (i+1) k (by omega)
        change n=massPrefix .live (contents t) k at pre;omega
      have yes : (contents t)[i].live=1 := by
        have step:=prefix_step .live (contents t) i hi
        change massPrefix .live (contents t) (i+1)=massPrefix .live (contents t) i+(contents t)[i].live at step
        have b:=bits (contents t)[i] (List.getElem_mem hi);omega
      have least (j : ℕ) (h : Hit (contents t) center j) : i ≤ j := by
        obtain ⟨hj,raw,lit⟩:=h
        have kj:=(cut j hj).mp raw.ge
        by_contra before
        have p1:=prefix_mono .live (contents t) k j kj
        have p2:=prefix_mono .live (contents t) (j+1) i (by omega)
        have step:=prefix_step .live (contents t) j hj
        change massPrefix .live (contents t) (j+1)=massPrefix .live (contents t) j+(contents t)[j].live at step
        change n=massPrefix .live (contents t) k at pre;omega
      have above : center ≤ centerOf t i := by rw [row_at _ _ hi];exact (cut i hi).mpr first
      have compute : findId t center=if center<centerOf t i then none else some i := by
        simp only [findId,if_neg exceeded,show beforeLive t center=n from rfl,if_pos remaining,index]
      rw [compute]
      by_cases far : center<centerOf t i
      · simp only [if_pos far,reduceCtorEq,false_iff,not_and];intro hit
        have later:=least id hit
        obtain ⟨hid,v,_⟩:=hit
        have p:=prefix_mono .letters (contents t) (i+1) (id+1) (by omega)
        rw [row_at t i hi] at far;change massPrefix .letters (contents t) (id+1)=center at v;omega
      · simp only [if_neg far,Option.some.injEq]
        have hit : Hit (contents t) center i := ⟨hi,by rw [←row_at t i hi];omega,yes⟩
        constructor
        · rintro rfl;exact ⟨hit,least⟩
        · rintro ⟨hitId,minimal⟩;exact Nat.le_antisymm (least id hitId) (minimal i hit)
    · have failed : findId t center=none := by
        simp only [findId,if_neg exceeded,show beforeLive t center=n from rfl,if_neg remaining]
      simp only [failed,reduceCtorEq,false_iff,not_and];intro hit
      obtain ⟨hj,row,live⟩:=hit
      have kj:=(cut id hj).mp row.ge
      have low:=prefix_mono .live (contents t) k id kj
      have high:=prefix_mono .live (contents t) (id+1) (contents t).length (by omega)
      have step:=prefix_step .live (contents t) id hj
      change massPrefix .live (contents t) (id+1)=massPrefix .live (contents t) id+(contents t)[id].live at step
      rw [totalAt] at high;change n=massPrefix .live (contents t) k at pre;omega

private theorem encoded_rows (t : FrozenAnchorCoordinates.Node) : contents (encode gapPayload t)=t.contents.map gapPayload := by
  induction t with
  | leaf _ _=>rfl
  | two _ _ _ a b ia ib=>simp [encode,contents,MeasuredSequence.Tree.contents,ia,ib]
  | three _ _ _ a b c ia ib ic=>simp [encode,contents,MeasuredSequence.Tree.contents,ia,ib,ic,List.append_assoc]

private theorem observed_at (xs : List FrozenAnchorCoordinates.Gap) (off i : ℕ) (valid : i<xs.length) :
    (FrozenAnchorCoordinates.observed off xs)[i]?=some (off+massPrefix .letters (xs.map gapPayload) (i+1),xs[i].alive) := by
  induction xs generalizing i off with
  | nil=>simp at valid
  | cons g xs ih=>
    cases i with
    | zero=>simp [FrozenAnchorCoordinates.observed,massPrefix,total,weight,gapPayload]
    | succ i=>
      have hi : i<xs.length := by simpa using valid
      simp only [FrozenAnchorCoordinates.observed,List.getElem?_cons_succ,List.getElem_cons_succ,ih _ _ hi,
        List.map_cons,massPrefix,List.take_succ_cons,total,List.sum_cons,weight,gapPayload,Nat.add_assoc]

private theorem physical_hits (t : FrozenAnchorCoordinates.Node) (center id : ℕ) :
    Hit (contents (encode gapPayload t)) center id ↔ (FrozenAnchorCoordinates.observed 0 t.contents)[id]?=some (center,true) := by
  rw [encoded_rows]
  by_cases valid : id<t.contents.length
  · have yes:=observed_at t.contents 0 id valid
    simp only [Nat.zero_add] at yes
    rw [yes];simp only [Hit,List.length_map,List.getElem_map,Option.some.injEq,Prod.mk.injEq,gapPayload]
    cases flag : t.contents[id].alive <;> simp [valid,flag]
  · have length (xs : List FrozenAnchorCoordinates.Gap) (off : ℕ) : (FrozenAnchorCoordinates.observed off xs).length=xs.length := by
      induction xs generalizing off with
      | nil=>rfl
      | cons g xs ih=>simp [FrozenAnchorCoordinates.observed,ih]
    simp [Hit,valid,List.getElem?_eq_none (by rw [length];omega : (FrozenAnchorCoordinates.observed 0 t.contents).length ≤ id)]

private theorem actual_find (t : FrozenAnchorCoordinates.Node) (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations t.height t) (center : ℕ) :
    findId (encode gapPayload t) center=(FrozenAnchorDirectory.erase (some t) center).2.1 := by
  have sound : MeasuredSequence.Sound FrozenAnchorCoordinates.operations (some t) := by
    intro w hw;obtain rfl:=Option.mem_some_iff.mp hw;exact g
  have spec:=frozen_anchor_deletion_directory (some t) sound center
  let z:=(FrozenAnchorDirectory.erase (some t) center).2.1
  let xs:=FrozenAnchorCoordinates.observed 0 t.contents
  have found : z.isSome=true ↔ (center,true)∈xs := by simpa [z,xs,MeasuredSequence.flatten] using spec.2.2.1
  have lowest : ∀ i∈z,xs[i]?=some (center,true) ∧ ∀ j,xs[j]?=some (center,true) → i ≤ j := by simpa [z,xs,MeasuredSequence.flatten] using spec.2.2.2.1
  have bits (x : Payload) (hx : x∈contents (encode gapPayload t)) : x.live ≤ 1 := by
    rw [encoded_rows] at hx
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    cases y with | mk d alive=>cases alive <;> simp [gapPayload]
  change _=z
  cases eq : z with
  | none=>
    cases v : findId (encode gapPayload t) center with
    | none=>rfl
    | some i=>
      have h:=(physical_hits t ..).mp ((answer_iff _ _ _ bits).mp v).1
      obtain ⟨hi,v⟩:=List.getElem?_eq_some_iff.mp h
      have inside : (center,true)∈xs := v ▸ List.getElem_mem hi
      have impossible:=found.mpr inside;rw [eq] at impossible;contradiction
  | some i=>
    obtain ⟨pos,least⟩:=lowest i eq
    exact (answer_iff _ _ _ bits).mpr ⟨(physical_hits t ..).mpr pos,fun j h=>least j ((physical_hits t ..).mp h)⟩

private theorem lessFrame {s d : NatState} (f : Frame s d) : sameOutside s d :=
  ⟨f.1.symm,f.2.1.symm,fun i _ h k l=>f.2.2 i h k l⟩
private theorem outer_join {s t d : NatState} (f : sameOutside s t) (g : sameOutside t d) : sameOutside s d :=
  ⟨g.1.trans f.1,g.2.1.trans f.2.1,fun i a b c e=>(g.2.2 i a b c e).trans (f.2.2 i a b c e)⟩
private theorem set_answer (s : NatState) (x : ℕ) : sameOutside s (s.put 46 x) := by
  refine ⟨rfl,rfl,?_⟩;intro i ne _ _ _
  simp [NatState.put,Function.update_of_ne ne]
private theorem kept {s t : NatState} (h : sameOutside s t) {i : ℕ} (big : 128 ≤ i) : t.mem i=s.mem i :=
  h.2.2 i (by omega) (by omega) (by omega) (by omega)
private theorem reg_small (R : ℕ) (s : NatState) (r : ℕ) (low : r<64) (fit : s.mem r<R) : (reg r).small R s.mem := ⟨Or.inl low,fit⟩

private theorem cachedRead (R p : ℕ) (s : NatState) (t : Tree) (r : ℕ) (lo : r<64) (root : s.mem r=p) (heap : stored R s.mem p t) (x : Axis) :
    (cell r (5+x.field)).small R s.mem ∧ (cell r (5+x.field)).eval s.mem=weight x t := by
  have H:=head t heap
  have da:=field_bounded x
  have eq : s.mem (p+(5+x.field))=weight x t := by simpa only [Nat.add_assoc] using (H.2.2 x).1
  have fit:=(H.2.2 x).2
  simp [cell,pointer,Expr.small,Expr.eval,Op.nat,Outside,root,lo,eq];omega

private theorem run_search (axis tally : Axis) (e : Expr) (R p q : ℕ) (s : NatState) (t : Tree) (heap : stored R s.mem p t)
    (root : s.mem 47=p) (key : e.eval s.mem=q) (checked : e.small R s.mem) (qfit : q<R) :
    ∃ k d,BEval R (search axis tally e) s k d ∧ k ≤ 5*height t+4 ∧ Frame s d ∧
      let z:=choose axis tally 0 q t
      d.mem 52=z.skipped ∧ stored R d.mem (d.mem 50) (.leaf z.item) := by
  have H:=head t heap
  let a:=s.put 51 q
  let b:=a.put 50 p
  let c:=b.put 52 0
  have fa:=wrote s 51 q (by simp)
  have fb:=wrote a 50 p (by simp)
  have fc:=wrote b 52 0 (by simp)
  have fp:=frame_trans (frame_trans fa fb) fc
  have one : BEval R (.set 51 e) s 1 a := setting checked key
  have av : a.mem 47=p := by simp [a,NatState.put,root]
  have two : BEval R (.set 50 (reg 47)) a 1 b := setting (reg_small R a 47 (by decide) (by omega)) av
  have three : BEval R (.set 52 0) b 1 c := .set (by change 0<R;omega)
  obtain ⟨n,d,work,cost,frame,_,mass,leaf⟩:=traverse axis tally R t c p q 0
    (transfer _ _ _ _ _ heap (fun i hi=>high fp hi)) (by simp [c,b,NatState.put])
    (by simp [c,b,a,NatState.put]) (by simp [c,NatState.put]) qfit (by simpa using (H.2.2 tally).2)
  exact ⟨_,d,.seq one (.seq two (.seq three work)),by omega,frame_trans fp frame,mass,leaf⟩

private theorem before_run (R p center : ℕ) (s : NatState) (t : Tree) (heap : stored R s.mem p t)
    (root : s.mem 47=p) (query : s.mem 48=center) (fit : center<R) :
    ∃ k d,BEval R getBefore s k d ∧ k ≤ 5*height t+5 ∧ Frame s d ∧ d.mem 52=beforeLive t center := by
  have H:=head t heap
  have a : (Expr.lit 0).small R s.mem := by change 0<R;omega
  have b:=reg_small R s 48 (by decide) (by omega)
  by_cases pos : 0<center
  · have c : (reg 48-1).small R s.mem := ⟨b,by change 1<R;omega⟩
    obtain ⟨k,d,work,cost,frame,answer,_⟩:=run_search .letters .live (reg 48-1) R p (center-1) s t heap root
      (by change s.mem 48-1=center-1;rw [query]) c (by omega)
    have test : (Expr.lit 0).eval s.mem<(reg 48).eval s.mem := by change 0<s.mem 48;omega
    exact ⟨_,d,.yes ⟨a,b⟩ test work,by omega,frame,by simpa [beforeLive,pos] using answer⟩
  · have test : (reg 48).eval s.mem ≤ (Expr.lit 0).eval s.mem := by change s.mem 48 ≤ 0;omega
    have z : BEval R (.set 52 0) s 1 (s.put 52 0) := .set a
    exact ⟨_,_,.no ⟨a,b⟩ test z,by omega,wrote s 52 0 (by simp),by simp [NatState.put,beforeLive,pos]⟩

private theorem candidate_props (t : Tree) (n : ℕ) (valid : n<weight .live t) :
    candidate t n<weight .rows t ∧ centerOf t (candidate t n) ≤ weight .letters t := by
  have count : (contents t).length=weight .rows t := by simpa [total,weight] using weight_lists .rows t
  obtain ⟨i,hi,_,_,info⟩:=chosen .live t n valid
  have eq : candidate t n=i := by simp [candidate,(info .rows 0).2,prefix_rows _ _ hi.le]
  rw [eq,row_at _ _ hi]
  refine ⟨by omega,?_⟩
  exact (prefix_mono .letters (contents t) _ _ (by omega : i+1 ≤ (contents t).length)).trans_eq ((prefix_all ..).trans (weight_lists ..))

private theorem run_candidate (R p center n : ℕ) (s : NatState) (t : Tree) (heap : stored R s.mem p t)
    (root : s.mem 47=p) (query : s.mem 48=center) (fit : center<R) (miss : s.mem 52=n) (remain : n<weight .live t) :
    let i:=candidate t n
    ∃ k d,BEval R checkCandidate s k d ∧ k ≤ 10*height t+12 ∧ sameOutside s d ∧
      d.mem 46=codeOf (if center<centerOf t i then none else some i) := by
  intro i
  have H:=head t heap
  have nfit:=remain.trans (H.2.2 .live).2
  have iBound:=candidate_props t n remain
  change i<weight .rows t ∧ centerOf t i ≤ weight .letters t at iBound
  have iFit:=iBound.1.trans (H.2.2 .rows).2
  obtain ⟨k,a,work,cost,fa,idx,_⟩:=run_search .live .rows (reg 52) R p n s t heap root miss
    (reg_small _ _ _ (by decide) (by omega)) nfit
  change a.mem 52=i at idx
  let b:=a.put 46 (i+1)
  have answer : BEval R (.set 46 (reg 52+1)) a 1 b := setting
    ⟨reg_small _ _ _ (by decide) (by omega),by change 1<R;omega⟩
    (by change a.mem 52+1=i+1;rw [idx])
  have fb:=outer_join (lessFrame fa) (set_answer a (i+1))
  have bkey : b.mem 52=i := by simp [b,NatState.put,idx]
  have broot : b.mem 47=p := (fb.2.2 47 (by decide) (by decide) (by decide) (by decide)).trans root
  obtain ⟨j,d,replay,readTime,fd,skipped,tip⟩:=run_search .rows .letters (reg 52) R p i b t
    (transfer _ _ _ _ _ heap (fun j hj=>kept fb hj)) broot bkey (reg_small _ _ _ (by decide) (by omega)) iFit
  have state:=outer_join fb (lessFrame fd)
  have dq : d.mem 48=center := (state.2.2 _ (by decide) (by decide) (by decide) (by decide)).trans query
  have droot : d.mem 50=d.mem 50 := rfl
  have raw:=cachedRead R (d.mem 50) d _ 50 (by decide) droot tip .letters
  change (cell 50 7).small R d.mem ∧ (cell 50 7).eval d.mem=(choose .rows .letters 0 i t).item.letters at raw
  have centerEq : d.mem 52+(cell 50 7).eval d.mem=centerOf t i := by simp only [centerOf,skipped,raw.2]
  have ceiling:=iBound.2.trans_lt (H.2.2 .letters).2
  have cond : (reg 48).small R d.mem ∧ (reg 52+cell 50 7).small R d.mem :=
    ⟨reg_small _ _ _ (by decide) (by omega),reg_small _ _ _ (by decide) (by omega),raw.1⟩
  have startEq : (reg 48).eval d.mem=center := dq
  have endEq : (reg 52+cell 50 7).eval d.mem=centerOf t i := centerEq
  by_cases tooFar : center<centerOf t i
  · have zz : BEval R (.set 46 0) d 1 (d.put 46 0) := .set (by change 0<R;omega)
    have less : (reg 48).eval d.mem<(reg 52+cell 50 7).eval d.mem := by rw [startEq,endEq];exact tooFar
    exact ⟨_,_,.seq work (.seq answer (.seq replay (.yes cond less zz))),by omega,
      outer_join state (set_answer d 0),by simp [codeOf,tooFar,NatState.put]⟩
  · have ge : (reg 52+cell 50 7).eval d.mem ≤ (reg 48).eval d.mem := by rw [startEq,endEq];omega
    have result : d.mem 46=i+1 := (fd.2.2 46 (by decide) (by decide) (by decide)).trans (by simp [b,NatState.put])
    exact ⟨_,_,.seq work (.seq answer (.seq replay (.no cond ge (.skip _)))),by omega,state,by simp [codeOf,tooFar,result]⟩

private theorem run_find (R p center : ℕ) (s : NatState) (t : Tree) (heap : stored R s.mem p t)
    (root : s.mem 47=p) (query : s.mem 48=center) (fit : center<R) :
    ∃ k d,BEval R locateCmd s k d ∧ k ≤ 15*height t+20 ∧ sameOutside s d ∧ d.mem 46=codeOf (findId t center) := by
  have H:=head t heap
  have raw:=cachedRead R p s t 47 (by decide) root heap .letters
  change (cell 47 7).small R s.mem ∧ (cell 47 7).eval s.mem=weight .letters t at raw
  have cFit:=reg_small R s 48 (by decide) (by omega)
  have cq : (reg 48).eval s.mem=center := query
  by_cases outside : weight .letters t<center
  · have lt : (cell 47 7).eval s.mem<(reg 48).eval s.mem := by rw [raw.2,cq];exact outside
    have answer : BEval R (.set 46 0) s 1 (s.put 46 0) := .set (by change 0<R;omega)
    exact ⟨_,_,.yes ⟨raw.1,cFit⟩ lt answer,by omega,set_answer s 0,by simp [findId,outside,NatState.put,codeOf]⟩
  · have le : (reg 48).eval s.mem ≤ (cell 47 7).eval s.mem := by rw [raw.2,cq];omega
    obtain ⟨i,a,before,cost,frame,rank⟩:=before_run R p center s t heap root query fit
    have rootA : a.mem 47=p := (frame.2.2 47 (by decide) (by decide) (by decide)).trans root
    have queryA : a.mem 48=center := (frame.2.2 48 (by decide) (by decide) (by decide)).trans query
    have memA:=transfer R _ _ _ _ heap (fun j hj=>high frame hj)
    have live:=cachedRead R p a t 47 (by decide) rootA memA .live
    change (cell 47 8).small R a.mem ∧ (cell 47 8).eval a.mem=weight .live t at live
    have bound : beforeLive t center ≤ weight .live t := by
      by_cases pos : 0<center
      · obtain ⟨j,hj,_,_,info⟩:=chosen .letters t (center-1) (by omega)
        simp only [beforeLive,if_pos pos,(info .live 0).2,Nat.zero_add]
        exact (prefix_mono .live (contents t) _ _ hj.le).trans_eq ((prefix_all ..).trans (weight_lists ..))
      · simp [beforeLive,pos]
    have rankTest : (reg 52).small R a.mem ∧ (cell 47 8).small R a.mem :=
      ⟨reg_small _ _ _ (by decide) (rank ▸ bound.trans_lt (H.2.2 .live).2),live.1⟩
    have eqR : (reg 52).eval a.mem=beforeLive t center := rank
    by_cases remaining : beforeLive t center<weight .live t
    · obtain ⟨j,d,done,work,fr,result⟩:=run_candidate R p center (beforeLive t center) a t memA rootA queryA fit rank remaining
      have low : (reg 52).eval a.mem<(cell 47 8).eval a.mem := by rw [eqR,live.2];exact remaining
      exact ⟨_,d,.no ⟨raw.1,cFit⟩ le (.seq before (.yes rankTest low done)),by omega,outer_join (lessFrame frame) fr,
        by simpa only [findId,if_neg outside,if_pos remaining] using result⟩
    · have ge : (cell 47 8).eval a.mem ≤ (reg 52).eval a.mem := by rw [eqR,live.2];omega
      have answer : BEval R (.set 46 0) a 1 (a.put 46 0) := .set (by change 0<R;omega)
      exact ⟨_,_,.no ⟨raw.1,cFit⟩ le (.seq before (.no rankTest ge answer)),by omega,
        outer_join (lessFrame frame) (set_answer a 0),by simp [findId,outside,remaining,codeOf,NatState.put]⟩

private theorem findRoom : locateCmd.room := by
  unfold locateCmd getBefore checkCandidate search program path leftChild rightChild field
  dsimp [cell,pointer,Cmd.room,Expr.need,Axis.field]
  (repeat' apply And.intro) <;> decide

private theorem native_find (σ w p center : ℕ) (s : NatState) (t : Tree) (heap : stored (cap σ) s.mem p t)
    (root : s.mem 47=p) (query : s.mem 48=center) (fit : center<cap σ) (wide : 8*(locateCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc) (code : At P pc (locateCmd.emit.code pc))
    (start : Matches s (view c)) :
    ∃ steps,steps ≤ (locateCmd.emit.size+2)*(15*height t+20) ∧ let out:=run P ω c steps
      out.pc=pc+locateCmd.emit.size ∧ (out.mem 46).toNat=codeOf (findId t center) ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j≠46 → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
      (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos := by
  obtain ⟨n,d,work,cost,frame,result⟩:=run_find (cap σ) p center s t heap root query fit
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ findRoom σ w wide s d n work P ω pc c entry code start
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ cost),finish,(matched.mem 46 (Or.inl (by decide))).trans result,
    matched.input.trans (frame.1.trans start.input.symm),matched.output.trans (frame.2.1.trans start.output.symm),?_,
    fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
  intro j ext h k l z;apply BitVec.eq_of_toNat_eq
  exact (matched.mem j ext).trans ((frame.2.2 j h k l z).trans (start.mem j ext).symm)

theorem solution (t : Tree) :
    locateCmd.room ∧
    (∀ (R p center : ℕ) (s : NatState),stored R s.mem p t → s.mem 47=p → s.mem 48=center → center<R →
      ∃ k d,BEval R locateCmd s k d ∧ k ≤ 15*height t+20 ∧ sameOutside s d ∧ d.mem 46=codeOf (findId t center)) ∧
    (∀ (σ w p center : ℕ) (s : NatState),stored (cap σ) s.mem p t → s.mem 47=p → s.mem 48=center → center<cap σ →
      8*(locateCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (locateCmd.emit.code pc) → Matches s (view c) →
        ∃ steps,steps ≤ (locateCmd.emit.size+2)*(15*height t+20) ∧ let out:=run P ω c steps
          out.pc=pc+locateCmd.emit.size ∧ (out.mem 46).toNat=codeOf (findId t center) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → j≠46 → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (g : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations g.height g →
      ∀ center,findId (encode gapPayload g) center=(FrozenAnchorDirectory.erase (some g) center).2.1 := by
  exact ⟨findRoom,fun R p center s=>run_find R p center s t,fun σ w p center s=>native_find σ w p center s t,actual_find⟩

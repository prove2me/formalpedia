-- Prove2me | solution 1 for DynApproxIdx.Main.native_frozen_anchor_directory_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:17:24.318572+00:00
-- url     : https://prove2.me/submissions/8e307ccc-1299-4145-8e84-7f10b4868b37

import Theorems.hex_b1.hex_a2.Thm_DynApproxIdx_Main_native_measured_anchor_lookup
import Definitions.hex_5d.hex_8b.Def_DynApproxIdx_Main_NativeFrozenDirectoryEdit
import Theorems.hex_68.hex_19.Thm_DynApproxIdx_Main_native_frozen_anchor_retirement_lookup
import Theorems.hex_31.hex_d0.Thm_DynApproxIdx_Main_native_measured_anchor_path_copy
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
import Theorems.hex_a4.hex_fb.Thm_DynApproxIdx_Main_frozen_anchor_deletion_directory
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.MeasuredAnchorRetirementSearch
open DynApproxIdx.Main.SignatureArena (cell pointer)
open DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.MeasuredAnchorPathCopy DynApproxIdx.Main.NativeFrozenDirectoryEdit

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

private theorem loaded_item (axis tally : Axis) (t : Tree) (q : ℕ) :
    (choose axis tally 0 q t).item=target axis q t :=
  ((native_measured_anchor_path_copy axis).2.1 t q).2 tally 0

private theorem changed_bound (e : Edit) (t : Tree) (q : ℕ) : ∀ a,
    weight a (repaired e q t) ≤ weight a t+(if a=Axis.letters then 1 else 0) := by
  induction t generalizing q with
  | leaf x=>
    intro a;cases a <;> cases e with
    | retire=>simp [repaired,replaceAt,weight,item,retiredItem,target]
    | shift ins=>cases ins <;> simp [repaired,replaceAt,weight,item,shiftedItem,target] <;> omega
  | fork a b ia ib=>
    intro dim
    by_cases small : q<weight (axis e) a
    · have h:=ia q dim
      simp only [repaired,replaceAt,target,if_pos small,weight]
      change _ ≤ _ at h;unfold repaired at h;omega
    · have h:=ib (q-weight (axis e) a) dim
      simp only [repaired,replaceAt,target,if_neg small,weight]
      unfold repaired at h;omega

private theorem budget (e : Edit) (R : ℕ) (t : Tree) (q : ℕ) (raw : weight .letters t+1<R)
    (other : ∀ dim,weight dim t<R) : ∀ dim,weight dim (repaired e q t)<R := by
  intro dim;have h:=changed_bound e t q dim
  cases dim <;> simp only [reduceCtorEq,↓reduceIte,Nat.add_zero] at h <;> first | exact h.trans_lt (other _) | exact h.trans_lt raw

private theorem old_word (R : ℕ) (s : NatState) (x : Payload) (tip : stored R s.mem (s.mem 50) (.leaf x)) (col : ℕ) (valid : col=4 ∨ col=5 ∨ col=7 ∨ col=8) :
    (cell 50 col).small R s.mem ∧ (cell 50 col).eval s.mem=(if col=4 then x.first else if col=5 then x.second else if col=7 then x.letters else x.live) := by
  have H:=head (.leaf x) tip
  rcases valid with rfl|rfl|rfl|rfl
  · have rd:=read_field s (R:=R) (p:=s.mem 50) rfl H.1 (by omega) (by omega : 4<R) tip.2.2.1 tip.2.2.2.2.1
    exact rd
  · have rd:=read_field s (R:=R) (p:=s.mem 50) rfl H.1 (by omega) (by omega : 5<R) tip.2.2.2.1 tip.2.2.2.2.2
    exact rd
  · exact cachedRead R _ s (.leaf x) 50 (by decide) rfl tip .letters
  · exact cachedRead R _ s (.leaf x) 50 (by decide) rfl tip .live

private def smallFrame (s d : NatState) := d.input=s.input ∧ d.output=s.output ∧
  ∀ i,i<7 ∨ 12 < i → d.mem i=s.mem i
private theorem small_refl (s : NatState) : smallFrame s s := ⟨rfl,rfl,by simp⟩
private theorem small_put (s : NatState) (r v : ℕ) (lo : 7 ≤ r) (hi : r ≤ 12) : smallFrame s (s.put r v) := by
  refine ⟨rfl,rfl,?_⟩;intro j h;simp [NatState.put,Function.update_of_ne (by omega : j≠r)]
private theorem small_join {s t d : NatState} (f : smallFrame s t) (g : smallFrame t d) : smallFrame s d :=
  ⟨g.1.trans f.1,g.2.1.trans f.2.1,fun i h=>(g.2.2 i h).trans (f.2.2 i h)⟩

private theorem values (e : Edit) (R : ℕ) (s : NatState) (x : Payload) (tip : stored R s.mem (s.mem 50) (.leaf x)) :
    ((rawExpr e).small R s.mem ∧ (rawExpr e).eval s.mem=(item e x).letters) ∧
    ((liveExpr e).small R s.mem ∧ (liveExpr e).eval s.mem=(item e x).live) ∧
    ((firstExpr e).small R s.mem ∧ (firstExpr e).eval s.mem=(item e x).first) ∧
    ((secondExpr e).small R s.mem ∧ (secondExpr e).eval s.mem=(item e x).second) := by
  have a:=old_word R s x tip 4 (by simp)
  have b:=old_word R s x tip 5 (by simp)
  have c:=old_word R s x tip 7 (by simp)
  have d:=old_word R s x tip 8 (by simp)
  have H:=head (.leaf x) tip
  have zero : (Expr.lit 0).small R s.mem := by change 0<R;omega
  have one : (Expr.lit 1).small R s.mem := by change 1<R;omega
  cases e with
  | retire=>exact ⟨c,⟨zero,rfl⟩,a,⟨zero,rfl⟩⟩
  | shift ins=>
    cases ins
    · have y : (rawExpr (.shift false)).small R s.mem ∧ (rawExpr (.shift false)).eval s.mem=x.letters-1 :=
        ⟨⟨c.1,one⟩,by change (cell 50 7).eval s.mem-1=x.letters-1;rw [c.2];rfl⟩
      exact ⟨y,d,y,b⟩
    · have y : (rawExpr (.shift true)).small R s.mem ∧ (rawExpr (.shift true)).eval s.mem=x.letters+1 :=
        ⟨⟨c.1,one⟩,by change (cell 50 7).eval s.mem+1=x.letters+1;rw [c.2];rfl⟩
      exact ⟨y,d,y,b⟩

private theorem keep_tip {s d : NatState} {R : ℕ} {x : Payload} (fr : smallFrame s d) (tip : stored R s.mem (s.mem 50) (.leaf x)) :
    stored R d.mem (d.mem 50) (.leaf x) := by
  rw [fr.2.2 50 (by omega)]
  exact transfer R _ _ _ _ tip (fun i hi=>fr.2.2 i (by omega))

private theorem load_arguments (e : Edit) (R : ℕ) (s : NatState) (x : Payload) (tip : stored R s.mem (s.mem 50) (.leaf x)) :
    ∃ d,BEval R (loadArgs e) s 6 d ∧ smallFrame s d ∧ arguments d.mem x (item e x) := by
  let a:=s.put 7 (item e x).letters
  let b:=a.put 8 (item e x).live
  let c:=b.put 9 (item e x).first
  let d:=c.put 10 (item e x).second
  let f:=d.put 11 x.letters
  let v:=f.put 12 x.live
  have fa:=small_put s 7 (item e x).letters (by decide) (by decide)
  have fb:=small_join fa (small_put a 8 (item e x).live (by decide) (by decide))
  have fc:=small_join fb (small_put b 9 (item e x).first (by decide) (by decide))
  have fd:=small_join fc (small_put c 10 (item e x).second (by decide) (by decide))
  have ff:=small_join fd (small_put d 11 x.letters (by decide) (by decide))
  have fv:=small_join ff (small_put f 12 x.live (by decide) (by decide))
  have v1:=(values e R s x tip).1
  have v2:=(values e R a x (keep_tip fa tip)).2.1
  have v3:=(values e R b x (keep_tip fb tip)).2.2.1
  have v4:=(values e R c x (keep_tip fc tip)).2.2.2
  have v5:=old_word R d x (keep_tip fd tip) 7 (by simp)
  have v6:=old_word R f x (keep_tip ff tip) 8 (by simp)
  exact ⟨v,.seq (setting v1.1 v1.2) (.seq (setting v2.1 v2.2) (.seq (setting v3.1 v3.2)
    (.seq (setting v4.1 v4.2) (.seq (setting v5.1 v5.2) (setting v6.1 v6.2))))),fv,by simp [arguments,v,f,d,c,b,a,NatState.put]⟩

private theorem target_small (axis dim : Axis) (t : Tree) (q : ℕ) : weight dim (.leaf (target axis q t)) ≤ weight dim t := by
  induction t generalizing q with
  | leaf _=>rfl
  | fork a b ia ib=>
    simp only [target];split
    · have h:=ia q;change _ ≤ weight dim a+weight dim b;omega
    · have h:=ib (q-weight axis a);change _ ≤ weight dim a+weight dim b;omega

private theorem argument_fit (e : Edit) (R : ℕ) (x : Payload) (s : NatState) (tip : stored R s.mem (s.mem 50) (.leaf x))
    (raw : x.letters+1<R) : (item e x).letters<R ∧ (item e x).live<R ∧ (item e x).first<R ∧ (item e x).second<R := by
  have live:=((head _ tip).2.2 .live).2
  change x.live<R at live
  have first:=tip.2.2.2.2.1
  have second:=tip.2.2.2.2.2
  cases e with
  | retire=>change x.letters<R ∧ 0<R ∧ x.first<R ∧ 0<R;omega
  | shift ins=>cases ins <;> simp only [item,shiftedItem,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem keep_heap {R top p : ℕ} {s d : NatState} {t : Tree} (original : placed R top s.mem p t)
    (fr : ∀ i,128 ≤ i → i<top → d.mem i=s.mem i) : placed R top d.mem p t :=
  (native_measured_anchor_allocation R top s).2.1 t p top d.mem original (Nat.le_refl _) fr

private theorem read_key (e : Edit) (R : ℕ) {s d : NatState}
    (h46 : d.mem 46=s.mem 46) (h48 : d.mem 48=s.mem 48)
    (safe : (keyExpr e).small R s.mem) : (keyExpr e).small R d.mem ∧ (keyExpr e).eval d.mem=(keyExpr e).eval s.mem := by
  cases e with
  | shift ins=>exact ⟨⟨safe.1,by simpa only [h48] using safe.2⟩,h48⟩
  | retire=>
    exact ⟨⟨⟨safe.1.1,by simpa only [h46] using safe.1.2⟩,safe.2⟩,by change d.mem 46-1=s.mem 46-1;rw [h46]⟩

private theorem apply_run (e : Edit) (R top p q : ℕ) (s : NatState) (t : Tree) (heap : placed R top s.mem p t)
    (dst : s.mem 6=top) (root : s.mem 47=p) (key : (keyExpr e).eval s.mem=q) (kfit : (keyExpr e).small R s.mem)
    (qfit : q<R) (room : top+9*(height t+1)<R) (rawRoom : weight .letters t+1<R) :
    let finish:=top+9*pathNodes (axis e) q t
    ∃ k d,BEval R (applyCmd e) s k d ∧ k ≤ 19*height t+37 ∧ frame s d top finish ∧
      d.mem 6=finish ∧ d.mem 47=top ∧ d.mem 46=s.mem 46 ∧ placed R finish d.mem top (repaired e q t) := by
  let x:=target (axis e) q t
  let u:=item e x
  have capTop : top<R := by omega
  have read:=(native_measured_anchor_allocation R top s).1 t p heap capTop.le
  have H:=head _ read
  obtain ⟨j,a,scan,size,fa,_,tip⟩:=run_search (axis e) .letters (keyExpr e) R p q s t read root key kfit qfit
  rw [loaded_item] at tip
  change stored R a.mem (a.mem 50) (.leaf x) at tip
  have raw:=target_small (axis e) .letters t q
  change x.letters ≤ weight .letters t at raw
  obtain ⟨f1,f2,f3,f4⟩:=argument_fit e R x a tip (by omega)
  obtain ⟨b,argsWork,fb,args⟩:=load_arguments e R a x tip
  have unchangedKey (i : ℕ) (lo : 12 < i) (h50 : i≠50) (h51 : i≠51) (h52 : i≠52) : b.mem i=s.mem i :=
    (fb.2.2 i (Or.inr lo)).trans (fa.2.2 i h50 h51 h52)
  have kx:=read_key e R (unchangedKey 46 (by decide) (by decide) (by decide) (by decide))
    (unchangedKey 48 (by decide) (by decide) (by decide) (by decide)) kfit
  let c:=b.put 51 q
  let d:=c.put 50 p
  let f:=d.put 47 top
  have s1 : BEval R (.set 51 (keyExpr e)) b 1 c := setting kx.1 (kx.2.trans key)
  have cr : c.mem 47=p := by
    simp only [c,NatState.put,Function.update_of_ne (by decide : 47≠51)]
    exact (unchangedKey 47 (by decide) (by decide) (by decide) (by decide)).trans root
  have s2 : BEval R (.set 50 (reg 47)) c 1 d := setting (reg_small R c 47 (by decide) (by omega)) cr
  have b6 : b.mem 6=top :=
    (fb.2.2 6 (by omega)).trans ((fa.2.2 6 (by decide) (by decide) (by decide)).trans dst)
  have d6 : d.mem 6=top := by simp [d,c,NatState.put,b6]
  have s3 : BEval R (.set 47 (reg 6)) d 1 f := setting (reg_small R d 6 (by decide) (by omega)) d6
  have prepared : BEval R (restoreRoot e) b 3 f := .seq s1 (.seq s2 s3)
  have memory (i : ℕ) (hi : 12 < i) (not47 : i≠47) (not50 : i≠50) (not51 : i≠51) (not52 : i≠52) : f.mem i=s.mem i := by
    simp only [f,d,c,NatState.put,Function.update_of_ne not47,Function.update_of_ne not50,Function.update_of_ne not51]
    exact unchangedKey i hi not50 not51 not52
  have ordinaryMem (i : ℕ) (ord : ordinary i) : f.mem i=s.mem i := by
    obtain ⟨sides,h46,h47,h50,h51,h52⟩:=ord
    simp only [f,d,c,NatState.put,Function.update_of_ne h47,Function.update_of_ne h50,Function.update_of_ne h51]
    exact (fb.2.2 i (by omega)).trans (fa.2.2 i h50 h51 h52)
  have nbound:=((native_measured_anchor_path_copy (axis e)).2.1 t q).1
  have ready : Ready R top p q f (axis e) u t := by
    refine ⟨keep_heap heap (fun i hi _=>memory i (by omega) (by omega) (by omega) (by omega) (by omega)),
      by simp [f,NatState.put,d6],by simp [f,d,NatState.put],by simp [f,d,c,NatState.put],by omega,qfit,?_,
      f1,f2,f3,f4,budget e R t q rawRoom (fun dim=>(H.2.2 dim).2)⟩
    simpa [arguments,f,d,c,NatState.put,u,x] using args
  obtain ⟨k,out,copy,cost,safe,cursor,tree⟩:=(native_measured_anchor_path_copy (axis e)).2.2.1 R top p q f u t ready
  have heapStart : 128 ≤ top := by cases t <;> rcases heap with ⟨lo,slot,_⟩ <;> omega
  have returned : out.mem 47=top :=
    (safe.2.2 47 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans (by simp [f,NatState.put])
  have kept46 : out.mem 46=s.mem 46 :=
    (safe.2.2 46 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans (memory 46 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨_,out,.seq scan (.seq argsWork (.seq prepared copy)),by omega,
    ⟨safe.1.trans (fb.1.trans fa.1.symm),safe.2.1.trans (fb.2.1.trans fa.2.1.symm),?_⟩,cursor,returned,kept46,tree⟩
  intro i ord ext
  exact (safe.2.2 i (by rcases ord with ⟨small,_⟩;omega) ord.2.2.2.1 ord.2.2.2.2.1 ext).trans (ordinaryMem i ord)

private theorem total_rows (t : Tree) : (contents t).length=weight .rows t := by
  induction t with
  | leaf _=>rfl
  | fork a b ia ib=>simp [contents,weight,ia,ib]

private theorem find_bound (t : Tree) (center id : ℕ) (hit : findId t center=some id) : id<weight .rows t := by
  unfold findId at hit
  split at hit
  · contradiction
  · dsimp only at hit
    split at hit
    next remaining=>
      split at hit
      · contradiction
      · obtain ⟨front,back,eq,num,_,_⟩:=(native_measured_anchor_lookup .live .rows).2.1 t _ remaining
        simp only [Option.some.injEq] at hit
        rw [←hit,candidate,num,←total_rows t,eq]
        simp [total,weight]
    next=>contradiction

private theorem earlyFrame {s a : NatState} (f : sameOutside s a) {lo hi : ℕ} : frame s a lo hi := by
  refine ⟨f.1,f.2.1,?_⟩;intro i ord _
  exact f.2.2 i ord.2.1 ord.2.2.2.1 ord.2.2.2.2.1 ord.2.2.2.2.2

private theorem prepend {s a d : NatState} {lo hi : ℕ} (f : sameOutside s a) (g : frame a d lo hi) : frame s d lo hi := by
  refine ⟨g.1.trans f.1,g.2.1.trans f.2.1,?_⟩;intro i ord outside
  exact (g.2.2 _ ord outside).trans ((earlyFrame (lo:=lo) (hi:=hi) f).2.2 _ ord outside)

private theorem edit_nonempty (e : Edit) (R top p center : ℕ) (s : NatState) (t : Tree)
    (heap : placed R top s.mem p t) (dst : s.mem 6=top) (root : s.mem 47=p) (key : s.mem 48=center)
    (cfit : center<R) (room : top+9*(height t+1)<R) (rawRoom : weight .letters t+1<R) :
    Ran e (nonempty e) R top p center s t (35*(height t+2)) := by
  have capTop : top<R := by omega
  have read:=(native_measured_anchor_allocation R top s).1 t p heap capTop.le
  have H:=head _ read
  cases e with
  | shift ins=>
    let a:=s.put 46 0
    have zero : BEval R (.set 46 0) s 1 a := .set (by change 0<R;omega)
    have fr:=set_answer s 0
    have placedA:=keep_heap heap (fun i hi _=>kept fr hi)
    have aroot : a.mem 47=p := by simp [a,NatState.put,root]
    have acur : a.mem 6=top := by simp [a,NatState.put,dst]
    have aval : a.mem 48=center := by simp [a,NatState.put,key]
    have a46 : a.mem 46=0 := by simp [a,NatState.put]
    have fetch:=cachedRead R p a t 47 (by decide) aroot (transfer _ _ _ _ _ read (fun i hi=>kept fr hi)) .letters
    change (cell 47 7).small R a.mem ∧ (cell 47 7).eval a.mem=weight .letters t at fetch
    have fits:=(reg_small R a 48 (by decide) (by omega))
    have cq : (reg 48).eval a.mem=center := aval
    by_cases hit : center<weight .letters t
    · obtain ⟨j,d,done,cost,frame,cursor,r,keep,tree⟩:=apply_run (.shift ins) R top p center a t placedA acur aroot cq fits cfit room rawRoom
      have lt : (reg 48).eval a.mem<(cell 47 7).eval a.mem := by rw [cq,fetch.2];exact hit
      simp only [Ran,plan,if_pos hit,edited,freshWords,answer,Option.elim_some,Option.isSome_some,↓reduceIte]
      exact ⟨_,d,.seq zero (.yes ⟨fits,fetch.1⟩ lt done),by omega,prepend fr frame,cursor,r,keep.trans a46,by rwa [r]⟩
    · have ge : (cell 47 7).eval a.mem ≤ (reg 48).eval a.mem := by rw [cq,fetch.2];omega
      simp only [Ran,plan,if_neg hit,edited,freshWords,answer,Option.elim_none,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact ⟨_,a,.seq zero (.no ⟨fits,fetch.1⟩ ge (.skip _)),by omega,earlyFrame fr,acur,aroot,a46,by rwa [aroot]⟩
  | retire=>
    obtain ⟨i,a,loc,locTime,fr,answerId⟩:=(native_frozen_anchor_retirement_lookup t).2.1 R p center s read root key cfit
    have aroot : a.mem 47=p := (fr.2.2 47 (by decide) (by decide) (by decide) (by decide)).trans root
    have acur : a.mem 6=top := (fr.2.2 6 (by decide) (by decide) (by decide) (by decide)).trans dst
    have nextHeap:=keep_heap heap (fun i hi _=>kept fr hi)
    have zero : (Expr.lit 0).small R a.mem := by change 0<R;omega
    cases named : findId t center with
    | none=>
      have code : a.mem 46=0 := by simpa [named,codeOf] using answerId
      have fits:=reg_small R a 46 (by decide) (by omega)
      have done : (reg 46).eval a.mem ≤ (Expr.lit 0).eval a.mem := by change a.mem 46 ≤ 0;omega
      simp only [Ran,plan,named,edited,freshWords,answer,codeOf,Option.elim_none,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Option.map_none,Option.getD_none]
      exact ⟨_,a,.seq loc (.no ⟨zero,fits⟩ done (.skip _)),by omega,earlyFrame fr,acur,aroot,code,by rwa [aroot]⟩
    | some q=>
      have code : a.mem 46=q+1 := by simpa [named,codeOf] using answerId
      have qsmall:=(find_bound t center q named).trans (H.2.2 .rows).2
      have codeFit:=(Nat.succ_le_of_lt (find_bound t center q named)).trans_lt (H.2.2 .rows).2
      have fits:=reg_small R a 46 (by decide) (by omega)
      have keyExpr : (NativeFrozenDirectoryEdit.keyExpr .retire).eval a.mem=q := by change a.mem 46-1=q;omega
      have checked : (NativeFrozenDirectoryEdit.keyExpr .retire).small R a.mem := ⟨fits,by change 1<R;omega⟩
      obtain ⟨j,d,done,cost,frame,cursor,r,keep,tree⟩:=apply_run .retire R top p q a t nextHeap acur aroot keyExpr checked qsmall room rawRoom
      have yes : (Expr.lit 0).eval a.mem<(reg 46).eval a.mem := by change 0<a.mem 46;omega
      simp only [Ran,plan,edited,freshWords,answer,named,codeOf,Option.elim_some,Option.isSome_some,↓reduceIte,Option.map_some,Option.getD_some]
      exact ⟨_,d,.seq loc (.yes ⟨zero,fits⟩ yes done),by omega,prepend fr frame,cursor,r,keep.trans code,by rwa [r]⟩

private theorem edit_run (e : Edit) (R top p center : ℕ) (s : NatState) (t : Tree)
    (heap : placed R top s.mem p t) (dst : s.mem 6=top) (root : s.mem 47=p) (key : s.mem 48=center)
    (cfit : center<R) (room : top+9*(height t+1)<R) (rawRoom : weight .letters t+1<R) :
    Ran e (editCmd e) R top p center s t := by
  obtain ⟨n,d,work,cost,result⟩:=edit_nonempty e R top p center s t heap dst root key cfit room rawRoom
  have H:=head _ ((native_measured_anchor_allocation R top s).1 t p heap (by omega))
  have before : (Expr.lit 0).eval s.mem<(reg 47).eval s.mem := by change 0<s.mem 47;omega
  exact ⟨_,d,.yes ⟨by change 0<R;omega,reg_small _ _ _ (by decide) (by omega)⟩ before work,by omega,result⟩

private theorem null_edit (e : Edit) (R : ℕ) (s : NatState) (pos : 0<R) (null : s.mem 47=0) :
    BEval R (editCmd e) s 2 (s.put 46 0) := by
  have stop : (reg 47).eval s.mem ≤ (Expr.lit 0).eval s.mem := by change s.mem 47 ≤ 0;omega
  exact .no ⟨pos,reg_small _ _ _ (by decide) (by omega)⟩ stop (.set pos)

set_option linter.unnecessarySeqFocus false in
private theorem edit_room (e : Edit) : (editCmd e).room := by
  have copy (axis : Axis) :=(native_measured_anchor_path_copy axis).1
  have locate:=(native_frozen_anchor_retirement_lookup (.leaf default)).1
  have applyEnough (e : Edit) : (applyCmd e).room := by
    change (search (axis e) .letters (keyExpr e)).room ∧ (loadArgs e).room ∧ (restoreRoot e).room ∧ (copyCmd (axis e)).room
    refine ⟨?_,?_,?_,copy _⟩
    all_goals cases e with
      | retire=>dsimp [search,program,path,leftChild,rightChild,field,axis,loadArgs,restoreRoot,keyExpr,rawExpr,liveExpr,firstExpr,secondExpr,cell,pointer,Cmd.room,Expr.need,Axis.field] <;> (repeat' apply And.intro) <;> decide
      | shift i=>cases i <;> dsimp [search,program,path,leftChild,rightChild,field,axis,loadArgs,restoreRoot,keyExpr,rawExpr,liveExpr,firstExpr,secondExpr,cell,pointer,Cmd.room,Expr.need,Axis.field] <;> (repeat' apply And.intro) <;> decide
  cases e with
  | retire=>
    change (_ ∧ _) ∧ (locateCmd.room ∧ (_ ∧ _) ∧ (applyCmd .retire).room ∧ True) ∧ (_ ∧ _)
    exact ⟨⟨by decide,by decide⟩,⟨locate,⟨by decide,by decide⟩,applyEnough _,trivial⟩,by decide,by decide⟩
  | shift i=>
    change (_ ∧ _) ∧ ((_ ∧ _) ∧ (_ ∧ _) ∧ (applyCmd (.shift i)).room ∧ True) ∧ (_ ∧ _)
    exact ⟨⟨by decide,by decide⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,applyEnough _,trivial⟩,by decide,by decide⟩

private theorem logical (g : FrozenAnchorCoordinates.Node) (ok : MeasuredSequence.Good FrozenAnchorCoordinates.operations g.height g) (p : ℕ) :
    (∀ ins,edited (.shift ins) p (encode gapPayload g)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins p g).1) ∧
    some (edited .retire p (encode gapPayload g))=(FrozenAnchorDirectory.erase (some g) p).1.map (encode gapPayload) ∧
    answer .retire p (encode gapPayload g)=codeOf (FrozenAnchorDirectory.erase (some g) p).2.1 := by
  have actual:=(native_measured_anchor_path_copy .letters).2.2.2.2 g.height g ok
  have find:=(native_frozen_anchor_retirement_lookup (encode gapPayload g)).2.2.2 g ok p
  refine ⟨?_,?_,by change codeOf _=codeOf _;rw [find]⟩
  · intro ins;rw [←actual.2.1 ins p]
    by_cases applies : p<weight .letters (encode gapPayload g)
    <;> simp [edited,plan,shiftShape,applies,repaired,item,axis]
  · cases h : (FrozenAnchorDirectory.locate (some g) p).1 with
    | none=>simp only [FrozenAnchorDirectory.erase,h] at find ⊢;simp [edited,plan,find]
    | some j=>
      simp only [FrozenAnchorDirectory.erase,h] at find ⊢
      simp only [edited,plan,find,Option.elim_some,Option.map_some,Option.some.injEq]
      exact actual.2.2 j

private theorem machine (e : Edit) (σ w top p center : ℕ) (s : NatState) (t : Tree)
    (heap : placed (cap σ) top s.mem p t) (dst : s.mem 6=top) (root : s.mem 47=p) (key : s.mem 48=center)
    (cfit : center<cap σ) (room : top+9*(height t+1)<cap σ) (rawRoom : weight .letters t+1<cap σ)
    (wide : 8*((editCmd e).degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc) (code : At P pc ((editCmd e).emit.code pc)) (start : Matches s (view c)) :
    let finish:=top+freshWords e center t
    ∃ steps,steps ≤ ((editCmd e).emit.size+2)*(36*(height t+2)) ∧ let out:=run P ω c steps
      out.pc=pc+(editCmd e).emit.size ∧ (out.mem 6).toNat=finish ∧ (out.mem 47).toNat=(if (plan e t center).isSome then top else p) ∧
      (out.mem 46).toNat=answer e center t ∧ placed (cap σ) finish (fun j=>(out.mem j).toNat) (out.mem 47).toNat (edited e center t) ∧
      out.input=c.input ∧ out.output=c.output ∧ (∀ j,Outside 64 j → ordinary j → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
      (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos := by
  obtain ⟨n,d,work,cost,f,cursor,handle,id,placed⟩:=edit_run e (cap σ) top p center s t heap dst root key cfit room rawRoom
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ (edit_room e) σ w wide s d n work P ω pc c entry code start
  have rootEq:=(matched.mem 47 (Or.inl (by decide)))
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ cost),finish,(matched.mem 6 (Or.inl (by decide))).trans cursor,
    rootEq.trans handle,(matched.mem 46 (Or.inl (by decide))).trans id,?_,matched.input.trans (f.1.trans start.input.symm),
    matched.output.trans (f.2.1.trans start.output.symm),?_,fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
  · rw [show ((run P ω c steps).mem 47).toNat=d.mem 47 from rootEq]
    exact (native_measured_anchor_allocation (cap σ) _ d).2.1 _ _ _ _ placed (Nat.le_refl _) (fun j hj _=>matched.mem j (Or.inr hj))
  · intro j ext h region;apply BitVec.eq_of_toNat_eq
    exact (matched.mem j ext).trans ((f.2.2 j h region).trans (start.mem j ext).symm)

theorem solution (e : Edit) :
    (editCmd e).room ∧
    (∀ (R : ℕ) (s : NatState),0<R → s.mem 47=0 → BEval R (editCmd e) s 2 (s.put 46 0)) ∧
    (∀ (R top p center : ℕ) (s : NatState) (t : Tree),placed R top s.mem p t → s.mem 6=top → s.mem 47=p → s.mem 48=center →
      center<R → top+9*(height t+1)<R → weight .letters t+1<R → Ran e (editCmd e) R top p center s t) ∧
    (∀ (σ w top p center : ℕ) (s : NatState) (t : Tree),placed (cap σ) top s.mem p t → s.mem 6=top → s.mem 47=p → s.mem 48=center →
      center<cap σ → top+9*(height t+1)<cap σ → weight .letters t+1<cap σ →
      8*((editCmd e).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((editCmd e).emit.code pc) → Matches s (view c) →
        let finish:=top+freshWords e center t
        ∃ steps,steps ≤ ((editCmd e).emit.size+2)*(36*(height t+2)) ∧ let out:=run P ω c steps
          out.pc=pc+(editCmd e).emit.size ∧ (out.mem 6).toNat=finish ∧ (out.mem 47).toNat=(if (plan e t center).isSome then top else p) ∧
          (out.mem 46).toNat=answer e center t ∧ placed (cap σ) finish (fun j=>(out.mem j).toNat) (out.mem 47).toNat (edited e center t) ∧
          out.input=c.input ∧ out.output=c.output ∧ (∀ j,Outside 64 j → ordinary j → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (g : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations g.height g → ∀ p,
      (∀ ins,edited (.shift ins) p (encode gapPayload g)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins p g).1) ∧
      some (edited .retire p (encode gapPayload g))=(FrozenAnchorDirectory.erase (some g) p).1.map (encode gapPayload) ∧
      answer .retire p (encode gapPayload g)=codeOf (FrozenAnchorDirectory.erase (some g) p).2.1 := by
  exact ⟨edit_room e,null_edit e,edit_run e,machine e,logical⟩

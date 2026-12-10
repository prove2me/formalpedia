-- Prove2me | solution 1 for DynApproxIdx.Main.native_query_two_fringe_edge_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:29:10.180482+00:00
-- url     : https://prove2.me/submissions/cc2b27b0-a31f-4878-9837-f53c16e4bbad

import Theorems.hex_c1.hex_bd.Thm_DynApproxIdx_Main_native_clipped_anchor_edge_coordinates
import Definitions.hex_00.hex_00.Def_DynApproxIdx_Main_NativeFringeEdgeQuery
import Theorems.hex_9c.hex_2e.Thm_DynApproxIdx_Main_native_assemble_clipped_substring_rows
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
import Theorems.hex_b1.hex_a2.Thm_DynApproxIdx_Main_native_measured_anchor_lookup
import Theorems.hex_e2.hex_ca.Thm_DynApproxIdx_Main_indexed_anchor_edge_rows
import Definitions.hex_03.hex_36.Def_DynApproxIdx_Main_NativeAnchorEdgeBands
open DynApproxIdx.Main DynApproxIdx.Main.NativeAnchorEdgeBands DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
private theorem rankBound (n r i : ℕ) (lt:i<NativeAnchorEdgeBands.size n r) : rank n r i<n := by
  by_cases e:i<front n r <;> simp only [rank,e,if_true,if_false] <;> unfold size front back at * <;>omega
private theorem countBound (n r : ℕ) : NativeAnchorEdgeBands.size n r ≤ n := by simp [size,front,back];omega
private theorem offsetSize (n r : ℕ) : (AnchorCatalog.offsets n r).length=size n r := by simp [AnchorCatalog.offsets,size,back,front]
private theorem offsetRank (n r i : ℕ) (lt : i<size n r) : (AnchorCatalog.offsets n r)[i]'(by rw [offsetSize];exact lt)=rank n r i := by
  change (List.range (front n r) ++ (List.range (back n r)).map (n-back n r+·))[i]'(by simpa [size] using lt)=_
  by_cases left:i<front n r
  · rw [List.getElem_append_left (by simpa using left)];simp [rank,left]
  · rw [List.getElem_append_right (by simp;omega)];simp [rank,left]
private theorem regVal {R : ℕ} (s : NatState) (r v : ℕ) (lo:r<64) (bound:v<R) (eq:s.mem r=v) : V R s (reg r) v :=
  ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem litVal {R : ℕ} (s : NatState) (n : ℕ) (lt:n<R) : V R s (.lit n) n := ⟨lt,rfl⟩
private theorem adds {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.add u.2 v.2⟩
private theorem subs {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (a-b) (x-y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.sub u.2 v.2⟩
private theorem mins {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (.bin .min a b) (min x y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ min u.2 v.2⟩
private theorem setVal {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by
  obtain ⟨_,rfl⟩:=v;exact .set ‹_›
private theorem values {R n r : ℕ} {s : NatState} {a b : Expr} (u:V R s a n) (v:V R s b r) (one:1<R) :
    V R s (frontE a b) (front n r) ∧ V R s (backE a b) (back n r) := by
  have rad:=adds v (litVal s 1 one)
  exact ⟨mins u rad,mins (subs u (mins u rad)) rad⟩
private theorem core {R n r c dst b : ℕ} {ne re : Expr} {f : Cmd} {I : List ℕ→NatState→Prop}
    (h:Driver R n r c dst b ne re f I) (rest i : ℕ) (s : NatState) (len:i+rest=size n r) (iv:s.mem c=i) (inv:I ((AnchorCatalog.offsets n r).take i) s) :
    ∃ k d,k ≤ 1+rest*(b+4) ∧ BEval R (NativeAnchorEdgeBands.loop ne re c dst f) s k d ∧ d.mem c=size n r ∧ I (AnchorCatalog.offsets n r) d := by
  induction rest generalizing s i with
  | zero =>
    simp only [Nat.add_zero] at len;subst i
    have vi:=regVal (R:=R) s c _ h.counterSmall ((countBound ..).trans_lt h.numbers.1) iv
    obtain ⟨u,v⟩:=h.operands _ _ inv;obtain ⟨x,y⟩:=values u v h.numbers.2.2
    have limit:=adds x y
    refine ⟨1,s,by simp,.stop ⟨vi.1,limit.1⟩ (by rw [vi.2,limit.2];rfl),iv,?_⟩
    rwa [←offsetSize,List.take_length] at inv
  | succ rest ih =>
    have lt:i<size n r:=by omega
    have fit:=lt.trans_le (countBound ..)
    have vi:=regVal (R:=R) s c i h.counterSmall (fit.trans h.numbers.1) iv
    obtain ⟨u,v⟩:=h.operands _ _ inv;obtain ⟨x,y⟩:=values u v h.numbers.2.2
    have limit:=adds x y
    let t:=s.put dst (rank n r i)
    have rt:BEval R (route ne re c dst) s 2 t:=by
      by_cases left:i<front n r
      · have val : V R s (reg c) (rank n r i):=by simpa [rank,left] using vi
        exact .yes ⟨vi.1,x.1⟩ (by rw [vi.2,x.2];exact left) (setVal val)
      · have val : V R s (rankE ne re (reg c)) (rank n r i):=by simpa only [rank,if_neg left,rankE] using adds (subs u y) (subs vi x)
        exact .no ⟨vi.1,x.1⟩ (by rw [vi.2,x.2];omega) (setVal val)
    obtain ⟨k,z,bc,body,zi,iz⟩:=h.run i t lt (h.admin _ _ _ _ inv (.inr rfl))
      (by simp [t,NatState.put,Function.update_of_ne h.distinct,iv]) (by simp [t,NatState.put])
    let d:=z.put c (i+1)
    have iz':=h.admin _ _ c (i+1) iz (.inl rfl)
    obtain ⟨ticks,e,bt,tail_,ei,ie⟩:=ih (i+1) d (by omega) (by simp [d,NatState.put]) iz'
    have bump : BEval R (.set c (reg c+1)) z 1 d:=setVal (adds (regVal _ _ _ h.counterSmall (fit.trans h.numbers.1) zi) (litVal _ 1 h.numbers.2.2))
    exact ⟨_,e,by rw [Nat.succ_mul];omega,.more ⟨vi.1,limit.1⟩ (by rw [vi.2,limit.2];exact lt) (.seq rt (.seq body bump)) tail_,ei,ie⟩
private theorem full : Spec := by
  intro R n r c dst b ne re f I h s ready
  let t:=s.put c 0
  have inv:I ((AnchorCatalog.offsets n r).take 0) t:=by simpa using h.admin _ _ c 0 ready (.inl rfl)
  obtain ⟨k,d,bud,ev,dc,ok⟩:=core h _ 0 t (Nat.zero_add _) (by simp [t,NatState.put]) inv
  exact ⟨_,d,by omega,.seq (setVal (litVal _ 0 (by have :=h.numbers.2.2;omega))) ev,dc,ok⟩

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynBrooks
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

private theorem keep {s : NatState} {j v a : ℕ} (h:a≠j) : (s.put j v).mem a=s.mem a := by simp [NatState.put,Function.update_of_ne h]
private theorem empty {regs base} (s : NatState) (p:s.mem 31=base) : Emits regs base s [] s :=
  ⟨by simpa using p,by simp,fun _ _ _ _=>rfl,rfl,rfl⟩
private theorem appendEmit {regs : Finset ℕ} {base : ℕ} {s u d : NatState} {xs ys : List ℕ}
    (l:Emits regs base s xs u) (r:Emits regs (base+xs.length) u ys d) (low:128 ≤ base) (sm:∀i∈regs,i<64) :
    Emits regs base s (xs++ys) d := by
  refine ⟨by simpa [Nat.add_assoc] using r.ptr,?_,?_,r.inp.trans l.inp,r.output.trans l.output⟩
  · intro j hj
    by_cases small:j<xs.length
    · rw [List.getElem_append_left small]
      exact (r.frame _ (fun h=>by have :=sm _ h;omega) (by omega) (.inl (by omega))).trans (l.words _ small)
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      have e:base+j=base+xs.length+(j-xs.length):=by omega
      rw [e];exact r.words _ (by simp at hj;omega)
  · intro j nj np range;simp only [List.length_append] at range
    exact (r.frame _ nj np (by omega)).trans (l.frame _ nj np (by omega))
private theorem afterReg {regs : Finset ℕ} {base j v : ℕ} {s t : NatState} {xs : List ℕ} (e:Emits regs base s xs t)
    (low:128 ≤ base) (sm:j<64) (part:j∈regs) (np:j≠31) : Emits regs base s xs (t.put j v) := by
  refine ⟨(keep (Ne.symm np)).trans e.ptr,fun i h=>(keep (by omega)).trans (e.words i h),?_,e.inp,e.output⟩
  exact fun z nz zz far=>(keep (show z≠j from fun eq=>nz (eq.symm ▸ part))).trans (e.frame _ nz zz far)
private theorem widen {r x : Finset ℕ} {base : ℕ} {s t : NatState} {xs : List ℕ} (e:Emits r base s xs t) (incl:r⊆x) : Emits x base s xs t :=
  ⟨e.ptr,e.words,fun j nj np far=>e.frame _ (fun h=>nj (incl h)) np far,e.inp,e.output⟩
private theorem single {R base o w p : ℕ} {s : NatState}
    (floor:128 ≤ base) (fit:base+1<R) (ofit:o<R) (wf:w<R) (pf:p<R)
    (ptr:s.mem 31=base) (orig:s.mem 24=o) (width:s.mem 25=w) (pos:s.mem 27=p) :
    ∃ d,BEval R appendCmd s 2 d ∧ Emits ∅ base s [o+(p+1)*w] d := by
  let value:=o+(p+1)*w
  have addr:=regVal (R:=R) s 31 base (by decide) (by omega) ptr
  have vo:=regVal (R:=R) s 24 o (by decide) ofit orig
  have vw:=regVal (R:=R) s 25 w (by decide) wf width
  have vp:=adds (regVal (R:=R) s 27 p (by decide) pf pos) (litVal _ 1 (by omega))
  have val:=adds vo (show V R s ((reg 27+1)*reg 25) ((p+1)*w) from ⟨⟨vp.1,vw.1⟩,congrArg₂ Nat.mul vp.2 vw.2⟩)
  let t:=s.put base value
  have put:BEval R (.store (reg 31) (reg 24+(reg 27+1)*reg 25)) s 1 t:=by
    have e : BEval R (.store (reg 31) (reg 24+(reg 27+1)*reg 25)) s 1 (s.put ((reg 31).eval s.mem) ((reg 24+(reg 27+1)*reg 25 : Expr).eval s.mem)):=.store addr.1 (Or.inr (addr.2 ▸ floor)) val.1
    rwa [addr.2,val.2] at e
  have bump:=adds (regVal (R:=R) t 31 base (by decide) (by omega) ((keep (by omega)).trans ptr)) (litVal _ 1 (by omega))
  let d:=t.put 31 (base+1)
  refine ⟨d,.seq put (setVal bump),by simp [d,NatState.put],?_,?_,rfl,rfl⟩
  · intro i h;have eq:i=0:=by simp at h;omega
    subst i;simpa [d,t,NatState.put,Function.update_of_ne (by omega : base≠31),value]
  · intro j _ np range;simp only [List.length_singleton] at range
    exact (keep np).trans (keep (by omega))
private theorem innerSmall : ∀j∈innerRegs,j<64 := by decide
private theorem outerSmall : ∀j∈outerRegs,j<64 := by decide
private theorem innerRun {R b o n w a : ℕ} {s : NatState} (low:128 ≤ b) (hi:b+size n a<R)
    (lim:o<R ∧ n<R ∧ w<R ∧ a<R) (ptr:s.mem 31=b) (orig:s.mem 24=o) (width:s.mem 25=w) (arity:s.mem 26=n) (rad:s.mem 33=a) :
    ∃ k d,k ≤ 2+size n a*6 ∧ BEval R (scan (reg 26) (reg 33) 28 27 appendCmd) s k d ∧
      Emits innerRegs b s (rowCells (o,n,w) a) d := by
  let one:=fun j=>o+(j+1)*w
  let I:=fun (xs:List ℕ) t=>Emits innerRegs b s (xs.map one) t
  have preserved {xs : List ℕ} {t : NatState} (h:I xs t) (j : ℕ) (sm:j<64) (clear:j∉innerRegs) (np:j≠31) :=
    h.frame j clear np (.inl (by omega))
  have driver : Driver R n a 28 27 2 (reg 26) (reg 33) appendCmd I := by
    refine ⟨by decide,by decide,⟨lim.2.1,lim.2.2.2,by omega⟩,?_,?_,?_⟩
    · intro xs t inv;exact ⟨regVal _ _ _ (by decide) lim.2.1 ((preserved inv 26 (by decide) (by decide) (by decide)).trans arity),
        regVal _ _ _ (by decide) lim.2.2.2 ((preserved inv 33 (by decide) (by decide) (by decide)).trans rad)⟩
    · intro xs t j v inv eq;rcases eq with rfl|rfl <;>exact afterReg inv low (by decide) (by decide) (by decide)
    · intro i t lt inv counter dst
      let xs:=(AnchorCatalog.offsets n a).take i
      have hh:i<(AnchorCatalog.offsets n a).length:=by rwa [offsetSize]
      have length:(xs.map one).length=i:=by simp [xs,Nat.min_eq_left hh.le]
      obtain ⟨d,e,emit⟩:=single (base:=b+(xs.map one).length) (by omega) (by omega) lim.1 lim.2.2.1 ((rankBound n a i lt).trans lim.2.1)
        inv.ptr ((preserved inv 24 (by decide) (by decide) (by decide)).trans orig)
        ((preserved inv 25 (by decide) (by decide) (by decide)).trans width) dst
      have counter':d.mem 28=i:=(emit.frame _ (by simp) (by decide) (.inl (by omega))).trans counter
      refine ⟨2,d,by decide,e,counter',?_⟩
      change Emits _ _ _ (((AnchorCatalog.offsets n a).take (i+1)).map one) _
      rw [List.take_succ_eq_append_getElem hh,List.map_append,offsetRank n a i lt]
      exact appendEmit inv (widen emit (Finset.empty_subset _)) low innerSmall
  obtain ⟨k,d,bud,ev,_,done⟩:=full R n a 28 27 2 _ _ _ I driver s (empty s ptr)
  exact ⟨k,d,bud,ev,done⟩
private def readerRegs : Finset ℕ := {24,25,26,50,51,52}
private def rowRegs : Finset ℕ := readerRegs ∪ innerRegs
private def fetch := cmds [.set 50 (reg 32),.set 51 (reg 29),MeasuredAnchorRAMLookup.program .rows .letters,
  .set 24 (reg 52),.set 25 (field 5),.set 26 (field 4)]
private def Unchanged (r : Finset ℕ) (s d : NatState) := (∀j,j∉r → d.mem j=s.mem j) ∧ d.input=s.input ∧ d.output=s.output
private theorem samePut {r : Finset ℕ} (s : NatState) (x v : ℕ) (hx:x∈r) : Unchanged r s (s.put x v) :=
  ⟨fun j nj=>keep (fun e=>nj (e.symm ▸ hx)),rfl,rfl⟩
private theorem joinUnchanged {r s u d} (a : Unchanged r s u) (b : Unchanged r u d) : Unchanged r s d :=
  ⟨fun j h=>(b.1 j h).trans (a.1 j h),b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩
private theorem fetchRun {R root q : ℕ} {s : NatState} (t : Tree) (heap:stored R s.mem root t)
    (rootReg:s.mem 32=root) (key:s.mem 29=q) (fit:q<R) :
    let a:=choose .rows .letters 0 q t
    ∃ k d,k ≤ 5*height t+7 ∧ BEval R fetch s k d ∧ Unchanged readerRegs s d ∧
      d.mem 24=a.skipped ∧ d.mem 25=a.item.second ∧ d.mem 26=a.item.first ∧
      a.skipped<R ∧ a.item.second<R ∧ a.item.first<R := by
  intro target
  have bounds:=head t heap
  let u:=s.put 50 root
  let v:=u.put 51 q
  let z:=v.put 52 0
  have su:Unchanged readerRegs s u:=samePut _ _ _ (by decide)
  have uv:Unchanged readerRegs u v:=samePut _ _ _ (by decide)
  have vz:Unchanged readerRegs v z:=samePut _ _ _ (by decide)
  have sz:=joinUnchanged su (joinUnchanged uv vz)
  have sm : ∀j∈readerRegs,j<64:=by decide
  have rootPut:=setVal (r:=50) (regVal (R:=R) s 32 root (by decide) (by omega) rootReg)
  have keyPut:=setVal (r:=51) (regVal (R:=R) u 29 q (by decide) fit ((su.1 _ (by decide)).trans key))
  have saved:=transfer R _ z.mem t root heap (fun j hj=>sz.1 _ (fun h=>by have :=sm _ h;omega))
  obtain ⟨k,d,run,cost,f,_,off,leaf⟩:=traverse .rows .letters R t z root q 0 saved
    (by simp [z,v,u,NatState.put]) (by simp [z,v,NatState.put]) (by simp [z,NatState.put]) fit (by simpa using (bounds.2.2 .letters).2)
  have zd:Unchanged readerRegs z d:=by
    refine ⟨?_,f.1.symm,f.2.1.symm⟩;intro j c
    exact f.2.2 j (fun e=>c (e.symm ▸ (by decide : 50∈readerRegs))) (fun e=>c (e.symm ▸ (by decide : 51∈readerRegs))) (fun e=>c (e.symm ▸ (by decide : 52∈readerRegs)))
  have leafH:=head _ leaf
  have targetLimit (a : Tree) (q o : ℕ) : (choose .rows .letters o q a).skipped ≤ o+weight .letters a := by
    induction a generalizing o q with
    | leaf x=>simp [choose]
    | fork x y ix iy=>simp only [choose,weight];split
                      · exact (ix q o).trans (by omega)
                      · exact (iy _ _).trans (by omega)
  have ofit:target.skipped<R:=by have :=targetLimit t q 0;have :=(bounds.2.2 .letters).2;simpa using lt_of_le_of_lt (by simpa using targetLimit t q 0 : target.skipped ≤ weight .letters t) this
  let m:=d.put 24 target.skipped
  let n:=m.put 25 target.item.second
  let y:=n.put 26 target.item.first
  have dm:Unchanged readerRegs d m:=samePut _ _ _ (by decide)
  have mn:Unchanged readerRegs m n:=samePut _ _ _ (by decide)
  have ny:Unchanged readerRegs n y:=samePut _ _ _ (by decide)
  have vp:m.mem 50=d.mem 50:=keep (by decide)
  have wp:n.mem 50=d.mem 50:=(keep (by decide : 50≠25)).trans vp
  have mp:=read_field (R:=R) m vp leafH.1 (by omega) (by omega) ((keep (by omega : d.mem 50+5≠24)).trans leaf.2.2.2.1) leaf.2.2.2.2.2
  have np:=read_field (R:=R) n wp leafH.1 (by omega) (by omega) ((keep (by omega : d.mem 50+4≠25)).trans ((keep (by omega : d.mem 50+4≠24)).trans leaf.2.2.1)) leaf.2.2.2.2.1
  have eval:BEval R (MeasuredAnchorRAMLookup.program .rows .letters) v (1+k) d:=.seq (setVal (litVal _ 0 (by omega))) run
  exact ⟨_,y,by omega,.seq rootPut (.seq keyPut (.seq eval (.seq (setVal (regVal _ _ _ (by decide) ofit off)) (.seq (setting mp.1 mp.2) (.seq (setting np.1 np.2) (.skip _)))))),
    joinUnchanged sz (joinUnchanged zd (joinUnchanged dm (joinUnchanged mn ny))),by simp [y,n,m,NatState.put],by simp [y,n,NatState.put],by simp [y,NatState.put],
    ofit,leaf.2.2.2.2.2,leaf.2.2.2.2.1⟩
private theorem bandSize (n r : ℕ) : size n r ≤ 2*(r+1) := by unfold size back front;omega
private theorem cellLength (x : IndexedAnchorRows.Reading) (a : ℕ) : (rowCells x a).length ≤ 2*(a+1) := by
  simp only [rowCells,List.length_map,offsetSize];apply bandSize

open DynApproxIdx.Main.NativeAnchorRowSplit DynApproxIdx.Main.NativeFringeEdgeQuery
private theorem recordsLength (tree : NativeAnchorRowSplit.Part) (xs : List ℕ) (a : ℕ) :
    (xs.flatMap fun q=>rowCells (NativeFringeEdgeQuery.read tree q) a).length ≤ xs.length*(2*(a+1)) := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons];rw [Nat.succ_mul];have :=cellLength (NativeFringeEdgeQuery.read tree x) a;omega
private theorem wholeLength (tree : NativeAnchorRowSplit.Part) (d r a : ℕ) : (edges tree d r a).length ≤ capacity d r a := by
  unfold edges
  apply (recordsLength tree (AnchorCatalog.offsets (tally .rows tree) (d+r)) a).trans
  unfold capacity;rw [offsetSize];exact Nat.mul_le_mul_right _ (bandSize ..)
private theorem treeRun : RawSpec := by
  intro R base root d r a tree s low capacityFits rootFit radiusFit alphaFit countFit ptr rootReg rad outerRad rows heap
  let n:=tally .rows tree
  let radO:=d+r
  let block:=2*(a+1)
  let each:=fun q=>rowCells (NativeFringeEdgeQuery.read tree q) a
  let I:=fun (xs:List ℕ) t=>Emits outerRegs base s (xs.flatMap each) t
  have invariant {xs : List ℕ} {t : NatState} (ok:I xs t) (j : ℕ) (sm:j<64) (clear:j∉outerRegs) (np:j≠31) :=
    ok.frame j clear np (.inl (by omega))
  let h:=depth tree
  have driver : Driver R n radO 30 29 (5*h+9+12*(a+1)) (reg 35) (reg 34) processRow I := by
    refine ⟨by decide,by decide,⟨countFit,radiusFit,by omega⟩,?_,?_,?_⟩
    · intro xs t inv;exact ⟨regVal _ _ _ (by decide) countFit ((invariant inv _ (by decide) (by decide) (by decide)).trans rows),
        regVal _ _ _ (by decide) radiusFit ((invariant inv _ (by decide) (by decide) (by decide)).trans outerRad)⟩
    · intro xs t j v inv eq;rcases eq with rfl|rfl <;>exact afterReg inv low (by decide) (by decide) (by decide)
    · intro i t lt inv countI dest
      let q:=rank n radO i
      let xs:=(AnchorCatalog.offsets n radO).take i
      let values:=xs.flatMap each
      let next:=base+values.length
      have hh:i<(AnchorCatalog.offsets n radO).length:=by rwa [offsetSize]
      have lenX:xs.length=i:=by simp [xs,Nat.min_eq_left hh.le]
      have prefixBound:values.length ≤ i*block:=by simpa only [values,each,block,lenX] using recordsLength tree xs a
      have maxCount:=bandSize n radO
      have allBound:(i+1)*block ≤ capacity d r a := Nat.mul_le_mul_right block (by dsimp [radO] at maxCount lt;omega : i+1 ≤ 2*(d+r+1))
      have room:next+block<R:=by dsimp [next];rw [Nat.succ_mul] at allBound;omega
      have qo:q<n:=rankBound _ _ _ lt
      cases eq:tree with
      | none=>simp [n,eq,tally] at qo
      | some tr=>
        let shaped:=tr
        have upper:height shaped ≤ h:=by simp [shaped,h,eq,depth]
        have relation:let z:=choose .rows .letters 0 q shaped;(z.skipped,z.item.first,z.item.second)=NativeFringeEdgeQuery.read tree q:=by simp [eq,NativeFringeEdgeQuery.read,shaped]
        have stored0:MeasuredAnchorArena.placed R base s.mem root shaped:=by rwa [eq] at heap
        have preserved:= (native_measured_anchor_allocation R base s).2.1 shaped root base t.mem stored0 (by omega)
          (fun j hj end_=>inv.frame _ (fun h=>by have :=outerSmall _ h;omega) (by omega) (.inl end_))
        have storedT:=(native_measured_anchor_allocation R base t).1 shaped root preserved (by omega)
        obtain ⟨k,z,bud,act,uz,origin,width,arity,bounds⟩:=fetchRun shaped storedT
          ((invariant inv _ (by decide) (by decide) (by decide)).trans rootReg) dest (qo.trans countFit)
        let leaf:=choose .rows .letters 0 q shaped
        have baseZ:z.mem 31=next:=(uz.1 _ (by decide)).trans inv.ptr
        have radZ:z.mem 33=a:=(uz.1 _ (by decide)).trans ((invariant inv _ (by decide) (by decide) (by decide)).trans rad)
        have limit:=bandSize leaf.item.first a
        obtain ⟨m,y,innerBud,inner,write⟩:=innerRun (s:=z) (b:=next) (o:=leaf.skipped) (n:=leaf.item.first) (w:=leaf.item.second) (a:=a)
          (by dsimp [next];omega) (by change next+size leaf.item.first a<R;dsimp [block] at room;omega)
          ⟨bounds.1,bounds.2.2,bounds.2.1,alphaFit⟩ baseZ origin width arity radZ
        have moved:Emits outerRegs base s values z:=by
          refine ⟨baseZ,?_,?_,uz.2.1.trans inv.inp,uz.2.2.trans inv.output⟩
          · intro j hj;exact (uz.1 _ (fun h=>by have :=(show ∀i∈readerRegs,i<64 by decide) _ h;omega)).trans (inv.words _ hj)
          · intro j nj np far;exact (uz.1 _ (fun h=>nj ((show readerRegs⊆outerRegs by decide) h))).trans (inv.frame _ nj np far)
        have output:Emits outerRegs base s (values++rowCells (leaf.skipped,leaf.item.first,leaf.item.second) a) y :=
          appendEmit moved (widen write (show innerRegs⊆outerRegs by decide)) low outerSmall
        have ct:y.mem 30=i:=(write.frame _ (by decide) (by decide) (.inl (by dsimp [next];omega))).trans ((uz.1 _ (by decide)).trans countI)
        refine ⟨_,y,?_,.seq act inner,ct,?_⟩
        · change m ≤ 2+size leaf.item.first a*6 at innerBud;omega
        · change Emits _ _ _ (((AnchorCatalog.offsets n radO).take (i+1)).flatMap each) _
          rw [List.take_succ_eq_append_getElem hh,List.flatMap_append,List.flatMap_singleton,offsetRank n radO i lt]
          rwa [relation] at output
  obtain ⟨k,t,bud,ev,ct,emit⟩:=full R n radO 30 29 _ _ _ _ I driver s (empty s ptr)
  refine ⟨k,t,?_,ev,?_⟩
  · have :=bandSize n radO
    apply bud.trans
    unfold cost;change 2+size n radO*(5*h+9+12*(a+1)+4) ≤ 2+(2*(radO+1))*(5*h+13+12*(a+1))
    rw [show 5*h+9+12*(a+1)+4=5*h+13+12*(a+1) by omega];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bandSize n radO)) 2
  · exact emit

open DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.ClippedAnchor
private abbrev W:=List ParseSymbol
private abbrev vol (s : W):=(fragmentSpelling s).length
private theorem offset_length (n r : ℕ) : (offsets n r).length ≤ 2*(r+1) := by
  simp [offsets]; omega

private theorem offset_mem (n r j : ℕ) :
    j∈offsets n r ↔ j<n ∧ (j≤r ∨ n ≤ j+r+1) := by
  simp only [offsets,List.mem_append,List.mem_range,List.mem_map]
  constructor
  · rintro (a|⟨b,lim,eq⟩) <;> omega
  · rintro ⟨lim,left|right⟩
    · left; omega
    · by_cases lb : j < min n (r+1)
      · exact Or.inl lb
      · right
        exact ⟨j-(n-min (n-min n (r+1)) (r+1)),by omega,by omega⟩

private def stops (base : ℕ) : Rows → List ℕ
  | [] => []
  | row::rest => (base+row.2)::stops (base+row.2) rest

private theorem stops_shift (l : Rows) (d o : ℕ) :
    stops (d+o) l=(stops o l).map (d+·) := by
  induction l generalizing o with
  | nil => rfl
  | cons x xs ih => simp only [stops,List.map_cons,Nat.add_assoc,ih]

private theorem table_rows (s : W) :
    expand (parseRuns s)=s ∧ (layerRunEnds s).map (·+1)=stops 0 (parseRuns s) ∧
      ∀ row∈parseRuns s, 0<row.2 := by
  induction s with
  | nil => simp [expand,parseRuns,stops,layerRunEnds]
  | cons x xs ih =>
    obtain ⟨de,ends,pos⟩ := ih
    cases h : parseRuns xs with
    | nil =>
      have nil : xs=[] := by simpa [h,expand] using de.symm
      subst xs
      simp [expand,parseRuns,stops,layerRunEnds]
    | cons row rest =>
      obtain ⟨y,n⟩ := row
      have npos : 0<n := pos (y,n) (by simp [h])
      rw [h] at de ends
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt npos)
      have hd : xs.head?=some y := by
        rw [←de];simp [expand,List.replicate_succ]
      have move : (stops 0 ((y,m+1)::rest)).map (1+·)=stops 0 ((y,m+1+1)::rest) := by
        simp only [stops,Nat.zero_add,List.map_cons]
        rw [show m+1+1=1+(m+1) by omega,stops_shift rest 1 (m+1)]
      have mapEnds : ((layerRunEnds xs).map (1+·)).map (·+1)=((layerRunEnds xs).map (·+1)).map (1+·) := by
        simp only [List.map_map,Function.comp_def,Nat.add_assoc]
      by_cases eq : x=y
      · subst y
        simp only [parseRuns,h,if_true,layerRunEnds,hd,mapEnds,ends,move,true_and]
        refine ⟨?_,?_⟩
        · rw [←de];simp [expand,List.replicate_succ]
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · omega
          · exact pos row (by simp [h,memb])
      · simp only [parseRuns,h,if_neg eq,layerRunEnds,hd,Option.some.injEq,Ne.symm eq,if_false,List.map_cons,Nat.zero_add,mapEnds,ends]
        refine ⟨?_,?_,?_⟩
        · rw [←de];simp [expand]
        · change 1::(stops 0 ((y,m+1)::rest)).map (1+·)=1::stops 1 ((y,m+1)::rest)
          exact congrArg (1::·) (by simpa using (stops_shift ((y,m+1)::rest) 1 0).symm)
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · exact Nat.zero_lt_succ 0
          · exact pos row (by simpa [h] using memb)

private theorem raw_center (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    endpoint s ((expand pre).length+j)=vol (expand pre)+(j+1)*x.spell.length := by
  have de := (table_rows s).1.symm
  rw [row] at de
  have eq : s=expand pre++(List.replicate n x++expand post) := by simpa [expand] using de
  rw [endpoint,eq,Nat.add_assoc,List.take_length_add_append,
      List.take_append_of_le_length (by simp;omega : j+1 ≤ (List.replicate n x).length)]
  simp [vol,fragmentSpelling,List.take_replicate,min_eq_left (show j+1 ≤ n by omega),List.flatMap_replicate,List.length_flatten]


open DynApproxIdx.Main.IndexedAnchorRows (NumericRow packed)
open DynApproxIdx.Main.NativeAnchorFringeAssembly (pack payload)
private theorem weight_append (a b : List NumericRow) : IndexedAnchorRows.weight (a++b)=IndexedAnchorRows.weight a+IndexedAnchorRows.weight b := by simp [IndexedAnchorRows.weight]
private theorem weight_map (rows : Rows) : IndexedAnchorRows.weight (rows.map packed)=vol (expand rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp [IndexedAnchorRows.weight,vol,expand,fragmentSpelling,packed,List.flatMap_replicate,List.length_flatten] at ih ⊢
    omega

private theorem population (t : Part) : tally .rows t=(flat t).length := by
  cases t with
  | none=>rfl
  | some t=>
    change weight .rows t=(contents t).length
    induction t <;>simp_all [weight,contents]
private theorem rowCount (xs : List Payload) : total .rows xs=xs.length := by induction xs <;>simp_all [total,weight,Nat.add_comm]
private theorem numWeight (xs : List NumericRow) : total .letters (xs.map payload)=IndexedAnchorRows.weight xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,total,List.sum_cons,weight,IndexedAnchorRows.weight,payload,rowPayload] at ih ⊢;rw [ih]
private theorem readOk (tree : Part) (q : ℕ) (bound:q<(flat tree).length) :
    let row:=(flat tree)[q]
    NativeFringeEdgeQuery.read tree q=(total .letters ((flat tree).take q),row.first,row.second) := by
  cases tree with
  | none=>simp [flat] at bound
  | some t=>
    let z:=choose .rows .letters 0 q t
    have qok:q<weight .rows t:=by change q<tally .rows (some t);rwa [population]
    obtain ⟨pre,post,seq,orig,idx,rem⟩:=native_measured_anchor_lookup .rows .letters |>.2.1 t q qok
    change z.skipped=total .letters pre at orig
    change contents t=pre++z.item::post at seq
    change q=total .rows pre+z.residual at idx
    change z.residual<1 at rem
    have rank:q=pre.length:=by rw [rowCount] at idx;omega
    have get:(contents t)[q]'bound=z.item:=by simp [seq,rank]
    have preceding:(contents t).take q=pre:=by simp [seq,rank]
    change (z.skipped,z.item.first,z.item.second)=(total .letters ((contents t).take q),(contents t)[q].first,(contents t)[q].second)
    rw [get,preceding,orig]
private theorem exactEdges : ExactSpec := by
  intro word tree d r a src
  refine ⟨?_,wholeLength tree d r a⟩
  have n:tally .rows tree=(parseRuns word).length:=by rw [population,src];simp [pack]
  simp only [edges,n,centers]
  apply List.flatMap_congr;intro q member
  have valid:q<(parseRuns word).length:=((offset_mem ..).mp member).1
  let row:=(parseRuns word)[q];let pre:=(parseRuns word).take q;let post:=(parseRuns word).drop (q+1)
  have cut:parseRuns word=pre++row::post:=by
    have eq:=List.take_append_drop q (parseRuns word);rw [List.drop_eq_getElem_cons valid] at eq;exact eq.symm
  have er:(parseRuns word).getD q (.letter 0,0)=row:=by simp [row,List.getD_eq_getElem?_getD,valid]
  have ok:q<(flat tree).length:=by rwa [←population,n]
  have rd:=readOk tree q ok
  have letter:total .letters ((flat tree).take q)=vol (expand pre):=by
    rw [src,pack,←List.map_take,←List.map_take,numWeight,weight_map]
  have item:(flat tree)[q]'ok=payload (packed row):=by simp [src,pack,row]
  change NativeFringeEdgeQuery.read tree q=(total .letters ((flat tree).take q),(flat tree)[q].first,(flat tree)[q].second) at rd
  rw [letter,item] at rd
  change NativeFringeEdgeQuery.read tree q=(vol (expand pre),row.2,row.1.spell.length) at rd
  rw [rd,er];unfold rowCells;apply List.map_congr_left;intro z mem
  exact (raw_center word pre post row.1 row.2 z cut ((offset_mem ..).mp mem).1).symm
private theorem allRegs : ∀j∈NativeFringeEdgeQuery.regs,j<64:=by decide
private theorem noReg (s : NatState) (x v j : ℕ) (ne:j≠x) : (s.put x v).mem j=s.mem j:=by simp [NatState.put,Function.update_of_ne ne]
private def Initial (R base root d r a : ℕ) (tree : Part) (s : NatState) := placedPart R base s.mem root tree ∧
  s.mem 31=base ∧ s.mem 32=root ∧ s.mem 33=a ∧ s.mem 34=d+r ∧ s.mem 35=tally .rows tree
private theorem initRun {R base root d r a : ℕ} {tree : Part} {s : NatState} (low:128 ≤ base) (room:base<R) (df:d+r<R) (af:a<R)
    (heap:placedPart R base s.mem root tree) (ptr:s.mem 53=root) (basePtr:s.mem 36=base) (alpha:s.mem 42=a) (reach:s.mem 43=d+r) :
    ∃ t,BEval R NativeFringeEdgeQuery.init s 6 t ∧ Initial R base root d r a tree t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,j∉([31,32,33,34,35]:List ℕ).toFinset → t.mem j=s.mem j := by
  have cFit:tally .rows tree<R:=by cases tree with
    | none=>change 0<R;omega
    | some t=>cases t <;>exact heap.2.2.2.1 .rows
  have rootFit:root<R:=by cases tree with
    | none=>change root=0 at heap;omega
    | some t=>cases t <;>have :=heap.2.1 <;>omega
  let u:=s.put 32 root;let v:=u.put 31 base;let x:=v.put 33 a;let y:=x.put 34 (d+r)
  let t:=y.put 35 (tally .rows tree)
  have afterY (j : ℕ) (n:j≠31 ∧ j≠32 ∧ j≠33 ∧ j≠34) : y.mem j=s.mem j :=
    (noReg x _ _ _ n.2.2.2).trans ((noReg v _ _ _ n.2.2.1).trans ((noReg u _ _ _ n.1).trans (noReg s _ _ _ n.2.1)))
  have afterT (j : ℕ) (c:j∉([31,32,33,34,35]:List ℕ).toFinset) : t.mem j=s.mem j:=by
    simp at c;exact (noReg y _ _ _ (by tauto)).trans (afterY _ (by tauto))
  have p1:=setVal (r:=32) (regVal (R:=R) s 53 root (by decide) rootFit ptr)
  have p2:=setVal (r:=31) (regVal (R:=R) u 36 base (by decide) room ((noReg _ _ _ _ (by decide : 36≠32)).trans basePtr))
  have p3:=setVal (r:=33) (regVal (R:=R) v 42 a (by decide) af ((noReg _ _ _ _ (by decide : 42≠31)).trans ((noReg _ _ _ _ (by decide : 42≠32)).trans alpha)))
  have p4:=setVal (r:=34) (regVal (R:=R) x 43 (d+r) (by decide) df ((noReg _ _ _ _ (by decide : 43≠33)).trans ((noReg _ _ _ _ (by decide : 43≠31)).trans ((noReg _ _ _ _ (by decide : 43≠32)).trans reach))))
  have vroot:=regVal (R:=R) y 32 root (by decide) rootFit (by simp [y,x,v,u,NatState.put])
  have zero:V R y 0 0:=litVal _ 0 (by omega)
  have endC:BEval R (.ifLt 0 (reg 32) (.set 35 (.load (reg 32+6))) (.set 35 0)) y 2 t:=by
    cases tree with
    | none=>
      change root=0 at heap
      exact .no ⟨zero.1,vroot.1⟩ (by rw [vroot.2,zero.2,heap]) (setVal zero)
    | some tr=>
      have raw:=(native_measured_anchor_allocation R base s).1 _ _ heap room.le
      have head_:=head _ raw
      have addr:=adds vroot (litVal _ 6 (by omega))
      have cell:y.mem (root+6)=weight .rows tr:=(afterY _ (by omega)).trans (head_.2.2 .rows).1
      have val:V R y (.load (reg 32+6)) (weight .rows tr) := by
        have at':y.mem ((reg 32+6 : Expr).eval y.mem)=weight .rows tr:=addr.2 ▸ cell
        exact ⟨⟨addr.1,Or.inr (addr.2 ▸ (by omega : 128 ≤ root+6)),at'.trans_lt cFit⟩,at'⟩
      exact .yes ⟨zero.1,vroot.1⟩ (by rw [zero.2,vroot.2];omega) (setVal val)
  refine ⟨t,.seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq endC (.skip _))))),⟨?_,by simp [t,y,x,v,u,NatState.put],by simp [t,y,x,v,u,NatState.put],
    by simp [t,y,x,NatState.put],by simp [t,y,NatState.put],by simp [t,NatState.put]⟩,rfl,rfl,afterT⟩
  cases tree with
  | none=>exact heap
  | some tr=>exact (native_measured_anchor_allocation R base s).2.1 tr root base t.mem heap le_rfl (fun j hj _=>afterT _ (by simp;omega))
private theorem extractAll : DataSpec := by
  intro R base d r a j s ready placedBelow space df af output alpha reach
  obtain ⟨k,n,u,costN,spaceN,made,ptr,heap,iu,ou,frameU⟩:=native_assemble_clipped_substring_rows.2.1 R j s ready
  have low:=ready.leftArea.1;have up:=ready.leftArea.2;have floor:128 ≤ base:=by omega
  have Rb:base<R:=by omega
  have baseRoot:placedPart R base u.mem (u.mem 53) j.tree:=by
    cases e:j.tree with
    | none=>rwa [e] at heap
    | some tree=>
      rw [e] at heap;exact (native_measured_anchor_allocation R (j.top+n) u).2.1 tree _ base u.mem heap (by omega) (fun _ _ _=>rfl)
  have f (i : ℕ) (sm:i<64) (clear:i∉NativeAnchorFringeAssembly.regs) := frameU i clear (.inl (by omega))
  obtain ⟨v,start,state,iv,ov,frameV⟩:=initRun floor Rb df af baseRoot rfl ((f _ (by decide) (by decide)).trans output)
    ((f _ (by decide) (by decide)).trans alpha) ((f _ (by decide) (by decide)).trans reach)
  obtain ⟨rootHeap,base_,root_,a_,r_,n_⟩:=state
  have rootFits:u.mem 53<R:=by
    cases e:j.tree with
    | none=>rw [e] at baseRoot;change u.mem 53=0 at baseRoot;omega
    | some t=>rw [e] at baseRoot;cases t <;>have :=baseRoot.2.1 <;>omega
  have sizeFits:tally .rows j.tree<R:=by
    cases e:j.tree with
    | none=>change 0<R;omega
    | some t=>rw [e] at baseRoot;cases t <;>exact baseRoot.2.2.2.1 .rows
  obtain ⟨m,z,mc,collect_,result⟩:=treeRun R base (u.mem 53) d r a j.tree v floor space rootFits df af sizeFits base_ root_ a_ r_ n_ rootHeap
  refine ⟨_,n,z,by unfold runCost;omega,spaceN,.seq made (.seq start collect_),?_,result.ptr,result.words,result.inp.trans (iv.trans iu),result.output.trans (ov.trans ou),?_⟩
  · exact (result.frame _ (by decide) (by decide) (.inl (by omega))).trans ((frameV _ (by decide)).trans ptr)
  · intro x clear old fresh
    have cs:x∉NativeAnchorFringeAssembly.regs ∧ x∉outerRegs ∧ x∉({31,32,33,34,35}:Finset ℕ):=by simpa only [NativeFringeEdgeQuery.regs,Finset.mem_union,not_or,and_assoc] using clear
    exact (result.frame _ cs.2.1 (fun e=>cs.2.2 (e.symm ▸ (by decide : 31∈({31,32,33,34,35}:Finset ℕ)))) fresh).trans
      ((frameV _ (by simpa using cs.2.2)).trans (frameU _ cs.1 old))
private theorem hasRoom : NativeFringeEdgeQuery.program.room := by
  have make:=native_assemble_clipped_substring_rows.2.2.2.2
  have rows:=native_clipped_anchor_edge_coordinates.2.2.2
  dsimp only [NativeFringeEdgeQuery.program,NativeFringeEdgeQuery.init,cmds,Cmd.room,Expr.need]
  repeat' first | exact make | exact rows | apply And.intro | trivial | decide
private theorem linked : NativeFringeEdgeQuery.LinkedSpec := by
  intro word ops lo hi lt lim top part v σ w base reach alpha j s ready room extent reachFit alphaFit buf rad radius src first count left right wide P ω pc c entry code start xs
  have shape:=native_assemble_clipped_substring_rows.2.2.1 word ops lo hi lt lim j src first count left right
  have exact_:=(exactEdges part j.tree ops.length reach alpha shape.1).1
  change edges j.tree ops.length reach alpha=xs at exact_
  obtain ⟨k,n,u,costN,spaceN,ev,ptr,outPos,output,ii,oo,hold⟩:=extractAll (cap σ) base ops.length reach alpha j s ready room extent reachFit alphaFit buf rad radius
  rw [exact_] at outPos output hold
  obtain ⟨ticks,pay,last,fin,inside,resources⟩:=native_command_link _ hasRoom σ w wide s u k ev P ω pc c entry code start
  have floor:=ready.leftArea.1;have ceil:=ready.leftArea.2
  refine ⟨ticks,n,pay.trans (Nat.mul_le_mul_left _ costN),spaceN,last,(fin.mem 6 (.inl (by decide))).trans ptr,(fin.mem 31 (.inl (by decide))).trans outPos,
    fun i hi=>(fin.mem _ (.inr (by omega))).trans (output i hi),fin.input.trans (ii.trans start.input.symm),fin.output.trans (oo.trans start.output.symm),?_,fun i h=>(inside i h).2.2,resources⟩
  intro i ext clear rf bf;exact BitVec.eq_of_toNat_eq ((fin.mem i ext).trans ((hold i clear rf bf).trans (start.mem i ext).symm))
theorem solution : RawSpec ∧ ExactSpec ∧ DataSpec ∧ NativeFringeEdgeQuery.LinkedSpec ∧ NativeFringeEdgeQuery.program.room := by
  exact ⟨treeRun,exactEdges,extractAll,linked,hasRoom⟩

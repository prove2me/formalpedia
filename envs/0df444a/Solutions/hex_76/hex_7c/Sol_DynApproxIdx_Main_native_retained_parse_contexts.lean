-- Prove2me | solution 1 for DynApproxIdx.Main.native_retained_parse_contexts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:15:56.103006+00:00
-- url     : https://prove2.me/submissions/7495b507-905d-4560-812d-35eebc54a5bc

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
import Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion

open DynApproxIdx.Main NativeContextRead NativeParseInfo NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private structure Frame (q : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  out : d.output=s.output
  atCell : ∀j,j∉scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j
private theorem Frame.refl {q s} : Frame q s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.trans {q s u d} (a : Frame q s u) (b : Frame q u d) : Frame q s d :=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rng=>(b.atCell j nr rng).trans (a.atCell j nr rng)⟩
private theorem Frame.put {q} (s : NatState) {r : ℕ} (allowed : r∈scratch) (v : ℕ) : Frame q s (s.put r v) := by
  refine ⟨rfl,rfl,?_⟩;intro j nj _;have diff : j≠r := fun eq=>nj (eq ▸ allowed)
  simp [NatState.put,Function.update_of_ne diff]
private theorem Frame.heap {q s d} (f : Frame q s d) (j : ℕ) (lo : 128 ≤ j) (hi : j<q) : d.mem j=s.mem j := by
  exact f.atCell _ (by simp [scratch];omega) (Or.inl (by omega))
private theorem Frame.saved {q s d} (f : Frame q s d) (lo : 128 ≤ q) {i : ℕ} (small : i<64) (nr : i∉scratch) : d.mem i=s.mem i :=
  f.atCell i nr (Or.inl (by omega))
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)
private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : Frame q s d) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f.heap (p+5) (by omega) (by omega)];exact ia h1
    · rw [f.heap (p+6) (by omega) (by omega)];exact ib h2
private theorem accReg {R q p a j} {s : NatState} (bound : j<64) (v : ℕ) (ok : accumulator R q s.mem p a) : accumulator R q (s.put j v).mem p a := by
  cases a with
  | none => exact ok
  | some x =>
    obtain ⟨lo,hi,row,region⟩:=ok
    refine ⟨lo,hi,storedFrame row ?_,region⟩
    intro i low _;simp [NatState.put,Function.update_of_ne (by omega : i≠j)]
private theorem regHeap {m p a j} (bound : j<64) (lo : 128 ≤ p) (v : ℕ) (row : stored m p a) :
    stored (Function.update m j v) p a := by
  apply storedFrame row;intro i hi _;exact Function.update_of_ne (by omega : i≠j) _ _
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x :=
  ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem minus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e-f) (x-y) :=
  ⟨by change e.eval s.mem-f.eval s.mem=x-y;rw [a.1,b.1],a.2,b.2⟩
private theorem va {R C q} (s : NatState) (r p : ℕ) (small : r<64) (cc : s.mem 36=C) (ptr : s.mem r=p)
    (lo : 128 ≤ q) (high : q+19<R) (cap : base C p+19 ≤ q) : Value R s (address r) (base C p) := by
  simp only [base] at cap
  exact ⟨by change s.mem 36+32*s.mem r=C+32*p;rw [cc,ptr],(vr s 36 (by decide) cc (by omega)).2,
    (lit s (by omega : 32<R)).2,(vr s r small ptr (by omega)).2⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←ok.1];exact .set ok.2
private theorem countAt {m p a} (storedHere : stored m p a) : m (p+10)=a.count := by
  simpa [Summary.words] using storedHere 0 (by simp [Summary.words])
private theorem sizePos (t : Bin) : 0<size t := by induction t <;> simp_all [size]
private theorem absorbRun (mode : Pass) (rev : Bool) (R q cp : ℕ) (s : NatState) (a : Option Summary) (x : Summary)
    (ql : 128 ≤ q) (qh : q+19<R) (cl : 128 ≤ cp) (ch : cp+19 ≤ q) (cq : s.mem 37=q) (cc : s.mem 41=cp)
    (ac : accumulator R q s.mem (s.mem 40) a) (atx : stored s.mem cp x) (ok : safe mode rev R a x) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 37 ∧ BEval R (absorb mode rev) s cost d ∧ Frame q s d ∧
      accumulator R q d.mem (d.mem 40) (add mode rev a x) ∧
      ∀j,(j<7 ∨ 15<j) → (j<24 ∨ 26<j) → j≠40 → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j := by
  cases a with
  | none =>
    change s.mem 40=0 at ac
    let d:=s.put 40 cp
    have read:=vr s 41 (by decide) cc (by omega : cp<R)
    have use : BEval R (absorb mode rev) s 2 d := .no ⟨(lit s (by omega : 0<R)).2,(vr s 40 (by decide) ac (by omega)).2⟩
      (by change s.mem 40 ≤ 0;omega) (setV 40 read)
    refine ⟨2,d,by decide,use,Frame.put s (by decide : 40∈scratch) cp,?_,?_⟩
    · change accumulator R q d.mem (d.mem 40) (some x)
      rw [show d.mem 40=cp by simp [d,NatState.put]]
      exact ⟨cl,by omega,regHeap (by decide : 40<64) cl cp atx,Or.inr ch⟩
    · intro j _ _ hj _;simp [d,NatState.put,Function.update_of_ne hj]
  | some a =>
    obtain ⟨al,ah,ata,region⟩:=ac
    let l:=first rev (s.mem 40) cp
    let r:=first rev cp (s.mem 40)
    let x1:=first rev a x
    let x2:=first rev x a
    have hl : 128 ≤ l ∧ l+19<R ∧ stored s.mem l x1 := by cases rev <;> simp only [l,x1,first,Bool.false_eq_true,if_false,if_true] <;> exact ⟨by omega,by omega,by assumption⟩
    have hr : 128 ≤ r ∧ r+19<R ∧ stored s.mem r x2 := by cases rev <;> simp only [r,x2,first,Bool.false_eq_true,if_false,if_true] <;> exact ⟨by omega,by omega,by assumption⟩
    let s1:=s.put 25 l
    let s2:=s1.put 26 r
    let s3:=s2.put 24 q
    have f1:=Frame.put (q:=q) s (by decide : 25∈scratch) l
    have f2:=Frame.put (q:=q) s1 (by decide : 26∈scratch) r
    have f3:=Frame.put (q:=q) s2 (by decide : 24∈scratch) q
    have u1 : Value R s (reg (first rev 40 41)) l := by
      cases rev
      · exact vr s 40 (by decide) rfl (by omega)
      · exact vr s 41 (by decide) cc (by omega)
    have u2 : Value R s1 (reg (first rev 41 40)) r := by
      cases rev
      · exact vr s1 41 (by decide) (by simp [s1,NatState.put,r,first,cc]) (by change cp<R;omega)
      · exact vr s1 40 (by decide) (by simp [s1,NatState.put,r,first]) (by change s.mem 40<R;omega)
    have u3 := vr s2 37 (by decide) (by simpa [s2,s1,NatState.put] using cq : s2.mem 37=q) (by omega : q<R)
    have keep3 (j : ℕ) (lo : 128 ≤ j) : s3.mem j=s.mem j := by
      simp [s3,s2,s1,NatState.put,Function.update_of_ne (by omega : j≠24),Function.update_of_ne (by omega : j≠25),Function.update_of_ne (by omega : j≠26)]
    obtain ⟨k,v,small,run,inp,out,row,fr⟩:=native_parse_info_companion.1.2.1 mode R l r q x1 x2 s3 hl.1 hl.2.1 hr.1 hr.2.1 ql qh ok
      (by simp [s3,s2,s1,NatState.put]) (by simp [s3,s2,NatState.put]) (by simp [s3,NatState.put])
      (storedFrame hl.2.2 (fun j hj _=>keep3 j (by have:=hl.1;omega))) (storedFrame hr.2.2 (fun j hj _=>keep3 j (by have:=hr.1;omega)))
    have vf : Frame q s3 v := ⟨inp,out,fun j nr rng=>fr j (by simp [scratch] at nr;omega) rng⟩
    have vq : v.mem 37=q := (fr 37 (Or.inr (by decide)) (Or.inl (by omega))).trans (by simp [s3,s2,s1,NatState.put,cq])
    let d:=v.put 40 q
    have finish:=setV 40 (vr v 37 (by decide) vq (by omega : q<R))
    have trace := Executes.yes (y:=.set 40 (reg 41)) (a:=0) (b:=reg 40) ⟨(lit s (by omega : 0<R)).2,(vr s 40 (by decide) rfl (by omega : s.mem 40<R)).2⟩
      (by change 0<s.mem 40;omega) (.seq (setV 25 u1) (.seq (setV 26 u2) (.seq (setV 24 u3) (.seq run finish))))
    refine ⟨_,d,by omega,trace,(((f1.trans f2).trans f3).trans vf).trans (Frame.put _ (by decide : 40∈scratch) q),?_,?_⟩
    · change accumulator R q d.mem (d.mem 40) (some (combine mode x1 x2))
      rw [show d.mem 40=q by simp [d,NatState.put]]
      exact ⟨ql,qh,regHeap (by decide : 40<64) ql q row,Or.inl rfl⟩
    · intro j jr jp nj range
      have j24 : j≠24 := by omega
      have j25 : j≠25 := by omega
      have j26 : j≠26 := by omega
      change Function.update v.mem 40 q j=s.mem j
      rw [Function.update_of_ne nj,fr j jr range]
      simp [s3,s2,s1,NatState.put,Function.update_of_ne j24,Function.update_of_ne j25,Function.update_of_ne j26]
private theorem rootAt {R C q m p} {measure : Bin→Summary} (t : Bin) (h : treeAt R C q measure m p t) :
    128 ≤ p ∧ p+7 ≤ q ∧ 128 ≤ base C p ∧ base C p+19 ≤ q ∧ stored m (base C p) (measure t) ∧ (measure t).count=size t ∧ size t<R := by
  cases t <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
private def Answer (mode : Pass) (rev : Bool) (R q k : ℕ) (s : NatState) (a : Option Summary) :=
  ∃ (cost : ℕ) (d : NatState),cost ≤ k ∧ BEval R (program mode rev) s cost d ∧ Frame q s d ∧ d.mem 39=0 ∧ accumulator R q d.mem (d.mem 40) a
private theorem Answer.weaken {mode rev R q k k' s a} (le : k ≤ k') (ok : Answer mode rev R q k s a) : Answer mode rev R q k' s a := by
  obtain ⟨n,d,hn,out⟩:=ok;exact ⟨n,d,hn.trans le,out⟩
private theorem finished {mode rev R q} (s : NatState) (a : Option Summary) (pos : 0<R) (done : s.mem 39=0)
    (ok : accumulator R q s.mem (s.mem 40) a) : Answer mode rev R q 1 s a :=
  ⟨1,s,le_rfl,.stop ⟨(lit s pos).2,(vr s 39 (by decide) done pos).2⟩ (by change s.mem 39 ≤ 0;omega),.refl,done,ok⟩
private theorem full {mode rev R C q p n} {measure : Bin→Summary} (t : Bin) (s : NatState) (a : Option Summary)
    (ql : 128 ≤ q) (cap : q+19<R) (pos : 0<n) (small : n<R) (all : size t ≤ n)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (acc : accumulator R q s.mem (s.mem 40) a)
    (ok : safe mode rev R a (measure t)) : Answer mode rev R q 48 s (add mode rev a (measure t)) := by
  obtain ⟨pl,ph,bl,bh,row,rc,ts⟩:=rootAt _ atTree
  let cp:=base C p
  let u:=s.put 41 cp
  have setup:=setV 41 (va s 38 p (by decide) cc whereP ql cap bh)
  have su:=Frame.put (q:=q) s (by decide : 41∈scratch) cp
  have c1 : u.mem 41=cp := by simp [u,NatState.put]
  have ub : u.mem 39=n := by simp [u,NatState.put,bound]
  have uc : u.mem 37=q := by simp [u,NatState.put,dq]
  have rr : stored u.mem cp (measure t) := regHeap (by decide : 41<64) bl _ row
  have value:=vc u 41 10 cp (size t) (by decide) c1 bl (by omega) ((countAt rr).trans rc) ts
  have va39:=vr u 39 (by decide) ub small
  have ac : accumulator R q u.mem (u.mem 40) a := by rw [show u.mem 40=s.mem 40 by simp [u,NatState.put]];exact accReg (by decide : 41<64) _ acc
  obtain ⟨k,v,kh,absorb',uv,av,_⟩:=absorbRun mode rev R q cp u a _ ql cap bl bh uc c1 ac rr ok
  let d:=v.put 39 0
  have vd:=Frame.put (q:=q) v (by decide : 39∈scratch) 0
  have d0 : d.mem 39=0 := by simp [d,NatState.put]
  have ad : accumulator R q d.mem (d.mem 40) (add mode rev a (measure t)) := by
    rw [show d.mem 40=v.mem 40 by simp [d,NatState.put]];exact accReg (by decide : 39<64) _ av
  obtain ⟨z,e,zh,done,de,e0,ea⟩:=finished (mode:=mode) (rev:=rev) d _ (by omega : 0<R) d0 ad
  have go : BEval R (step mode rev) s (1+(1+(k+1))) d :=
    .seq setup (.no ⟨va39.2,value.2⟩ (by rw [va39.1,value.1];exact all) (.seq absorb' (setV 39 (lit v (by omega : 0<R)))))
  exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,(vr s 39 (by decide) bound small).2⟩
    (by change 0<s.mem 39;omega) go done,((su.trans uv).trans vd).trans de,e0,ea⟩
private def Next (R q : ℕ) (s d : NatState) (p n : ℕ) (a : Option Summary) :=
  Frame q s d ∧ d.mem 38=p ∧ d.mem 39=n ∧ accumulator R q d.mem (d.mem 40) a
private theorem partialRun {mode rev R C q p n fp sp} {measure : Bin→Summary} (t f g : Bin) (s : NatState) (a : Option Summary)
    (ql : 128 ≤ q) (cap : q+19<R) (small : n<R) (part : n<size t)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (fTree : treeAt R C q measure s.mem fp f) (sTree : treeAt R C q measure s.mem sp g)
    (fptr : s.mem (p+first rev 5 6)=fp) (sptr : s.mem (p+first rev 6 5)=sp)
    (acc : accumulator R q s.mem (s.mem 40) a) (ok : size f<n → safe mode rev R a (measure f)) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 47 ∧ BEval R (step mode rev) s cost d ∧
      (if size f<n then Next R q s d sp (n-size f) (add mode rev a (measure f)) else Next R q s d fp n a) := by
  obtain ⟨pl,ph,bl,bh,row,rc,ts⟩:=rootAt _ atTree
  obtain ⟨fl,fh,cl,ch,fr,fc,fs⟩:=rootAt _ fTree
  have sl:=(rootAt _ sTree).1
  have sh:=(rootAt _ sTree).2.1
  have fo : first rev 5 6 ≤ 6 := by cases rev <;> decide
  have so : first rev 6 5 ≤ 6 := by cases rev <;> decide
  let w:=s.put 41 (base C p)
  let y:=w.put 43 fp
  let z:=y.put 41 (base C fp)
  have sw:=Frame.put (q:=q) s (by decide : 41∈scratch) (base C p)
  have wy:=Frame.put (q:=q) w (by decide : 43∈scratch) fp
  have yz:=Frame.put (q:=q) y (by decide : 41∈scratch) (base C fp)
  have sz:=(sw.trans wy).trans yz
  have one:=setV 41 (va s 38 p (by decide) cc whereP ql cap bh)
  have wc : w.mem 41=base C p := by simp [w,NatState.put]
  have wp : w.mem 38=p := by simp [w,NatState.put,whereP]
  have wb : w.mem 39=n := by simp [w,NatState.put,bound]
  have wr : stored w.mem (base C p) (measure t) := regHeap (by decide : 41<64) bl _ row
  have left39:=vr w 39 (by decide) wb small
  have rootCount:=vc w 41 10 _ (size t) (by decide) wc bl (by omega) ((countAt wr).trans rc) ts
  have child:=vc (R:=R) w 38 (first rev 5 6) p fp (by decide) wp pl (by omega) ((sw.heap _ (by omega) (by omega)).trans fptr) (by omega)
  have two:=setV 43 child
  have three:=setV 41 (va (R:=R) y 43 fp (by decide) (by simp [y,w,NatState.put,cc]) (by simp [y,NatState.put]) ql cap ch)
  have z39 : z.mem 39=n := by simp [z,y,w,NatState.put,bound]
  have z38 : z.mem 38=p := by simp [z,y,w,NatState.put,whereP]
  have z43 : z.mem 43=fp := by simp [z,y,NatState.put]
  have z41 : z.mem 41=base C fp := by simp [z,NatState.put]
  have z37 : z.mem 37=q := by simp [z,y,w,NatState.put,dq]
  have z40 : z.mem 40=s.mem 40 := by simp [z,y,w,NatState.put]
  have ar : stored z.mem (base C fp) (measure f) := storedFrame fr (fun j lo hi=>sz.heap _ (by omega) (by omega))
  have ac : accumulator R q z.mem (z.mem 40) a := by
    rw [z40];apply accReg (by decide : 41<64);apply accReg (by decide : 43<64);exact accReg (by decide : 41<64) _ acc
  have childCount:=vc z 41 10 _ (size f) (by decide) z41 cl (by omega) ((countAt ar).trans fc) fs
  have right39:=vr z 39 (by decide) z39 small
  by_cases cut : size f<n
  · obtain ⟨k,v,kh,absorb',zv,av,stable⟩:=absorbRun mode rev R q _ z a _ ql cap cl ch z37 z41 ac ar (ok cut)
    let x:=v.put 39 (n-size f)
    let d:=x.put 38 sp
    have vx:=Frame.put (q:=q) v (by decide : 39∈scratch) (n-size f)
    have xd:=Frame.put (q:=q) x (by decide : 38∈scratch) sp
    have fv : Frame q s v := sz.trans zv
    have v39:=(stable 39 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z39
    have v41:=(stable 41 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z41
    have arV : stored v.mem (base C fp) (measure f) := storedFrame fr (fun j lo hi=>fv.heap _ (by omega) (by omega))
    have sub:=setV 39 (minus (vr v 39 (by decide) v39 small) (vc v 41 10 _ (size f) (by decide) v41 cl (by omega) ((countAt arV).trans fc) fs))
    have xp : x.mem 38=p := by
      change Function.update v.mem 39 (n-size f) 38=p
      rw [Function.update_of_ne (by decide : 38≠39)]
      exact (stable 38 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z38
    have tail:=setV 38 (vc (R:=R) x 38 (first rev 6 5) p sp (by decide) xp pl (by omega) (((fv.trans vx).heap _ (by omega) (by omega)).trans sptr) (by omega))
    have ad : accumulator R q d.mem (d.mem 40) (add mode rev a (measure f)) := by
      rw [show d.mem 40=v.mem 40 by simp [d,x,NatState.put]];apply accReg (by decide : 38<64);exact accReg (by decide : 39<64) _ av
    refine ⟨1+(1+(1+(1+(1+(k+(1+1)))))),d,by omega,.seq one (.yes ⟨left39.2,rootCount.2⟩ (by rw [left39.1,rootCount.1];exact part)
      (.seq two (.seq three (.yes ⟨childCount.2,right39.2⟩ (by rw [childCount.1,right39.1];exact cut) (.seq absorb' (.seq sub tail)))))),?_⟩
    rw [if_pos cut];exact ⟨(fv.trans vx).trans xd,by simp [d,NatState.put],by simp [d,x,NatState.put],ad⟩
  · let d:=z.put 38 fp
    have zd:=Frame.put (q:=q) z (by decide : 38∈scratch) fp
    have assign:=setV 38 (vr z 43 (by decide) z43 (by omega : fp<R))
    refine ⟨6,d,by decide,.seq one (.yes ⟨left39.2,rootCount.2⟩ (by rw [left39.1,rootCount.1];exact part)
      (.seq two (.seq three (.no ⟨childCount.2,right39.2⟩ (by rw [childCount.1,right39.1];omega) assign)))),?_⟩
    rw [if_neg cut]
    refine ⟨sz.trans zd,by simp [d,NatState.put],by simp [d,NatState.put,z39],?_⟩
    rw [show d.mem 40=z.mem 40 by simp [d,NatState.put]];exact accReg (by decide : 38<64) _ ac
private theorem groupsZero (rev : Bool) (measure : Bin→Summary) (t : Bin) : groups rev measure t 0=[] := by cases t <;> simp [groups]
private theorem groupsAll {n} (rev : Bool) (measure : Bin→Summary) (t : Bin) (pos : 0<n) (big : size t ≤ n) :
    groups rev measure t n=[measure t] := by cases t <;> simp [groups,big,Nat.ne_of_gt pos]
private def Reads (mode : Pass) (rev : Bool) (R C q : ℕ) (measure : Bin→Summary) (t : Bin) :=
  ∀ (p n : ℕ) (s : NatState) (a : Option Summary),128 ≤ q → q+19<R → n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=n →
    treeAt R C q measure s.mem p t → accumulator R q s.mem (s.mem 40) a → enough mode rev R (groups rev measure t n) a →
    Answer mode rev R q (48*(height t+1)+1) s (result mode rev (groups rev measure t n) a)
private theorem readFork {mode rev R C q p n fp sp} {measure : Bin→Summary} (t f g : Bin) (s : NatState) (a : Option Summary)
    (rf : Reads mode rev R C q measure f) (rg : Reads mode rev R C q measure g)
    (ql : 128 ≤ q) (cap : q+19<R) (pos : 0<n) (small : n<R) (part : n<size t)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (fTree : treeAt R C q measure s.mem fp f) (sTree : treeAt R C q measure s.mem sp g)
    (fptr : s.mem (p+first rev 5 6)=fp) (sptr : s.mem (p+first rev 6 5)=sp)
    (hf : height f<height t) (hg : height g<height t)
    (desc : groups rev measure t n=if size f<n then measure f::groups rev measure g (n-size f) else groups rev measure f n)
    (acc : accumulator R q s.mem (s.mem 40) a) (ok : enough mode rev R (groups rev measure t n) a) :
    Answer mode rev R q (48*(height t+1)+1) s (result mode rev (groups rev measure t n) a) := by
  have permit (cut : size f<n) : safe mode rev R a (measure f) := by rw [desc,if_pos cut] at ok;exact ok.1
  obtain ⟨k,d,kh,run,next⟩:=partialRun t f g s a ql cap small part cc dq whereP bound atTree fTree sTree fptr sptr acc permit
  have guard:=vr s 39 (by decide) bound small
  rw [desc] at ok ⊢
  by_cases cut : size f<n
  · rw [if_pos cut] at next ok ⊢
    obtain ⟨frame,dp,dn,ac⟩:=next
    obtain ⟨tk,e,lim,tail,ef,z0,ea⟩:=rg sp (n-size f) d _ ql cap (by omega) ((frame.saved ql (by decide) (by decide : 36∉scratch)).trans cc)
      ((frame.saved ql (by decide) (by decide : 37∉scratch)).trans dq) dp dn (treeFrame _ sTree frame) ac ok.2
    exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,guard.2⟩ (by rw [guard.1];exact pos) run tail,frame.trans ef,z0,ea⟩
  · rw [if_neg cut] at next ok ⊢
    obtain ⟨frame,dp,dn,ac⟩:=next
    obtain ⟨tk,e,lim,tail,ef,z0,ea⟩:=rf fp n d _ ql cap small ((frame.saved ql (by decide) (by decide : 36∉scratch)).trans cc)
      ((frame.saved ql (by decide) (by decide : 37∉scratch)).trans dq) dp dn (treeFrame _ fTree frame) ac ok
    exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,guard.2⟩ (by rw [guard.1];exact pos) run tail,frame.trans ef,z0,ea⟩
private theorem readTree (mode : Pass) (rev : Bool) (R C q : ℕ) (measure : Bin→Summary) (t : Bin) : Reads mode rev R C q measure t := by
  intro p n s a ql cap small cc dq whereP bound atTree acc ok
  induction t generalizing p n s a with
  | tip k id =>
    by_cases zero : n=0
    · rw [zero,groupsZero];exact (finished s a (by omega : 0<R) (bound.trans zero) acc).weaken (by omega)
    · have h : size (.tip k id) ≤ n := by change 1 ≤ n;omega
      rw [groupsAll rev measure _ (by omega) h] at ok ⊢
      exact (full _ s a ql cap (by omega) small h cc dq whereP bound atTree acc ok.1).weaken (by omega)
  | fork deg b c ib ic =>
    by_cases zero : n=0
    · rw [zero,groupsZero];exact (finished s a (by omega : 0<R) (bound.trans zero) acc).weaken (by omega)
    by_cases all : size (.fork deg b c) ≤ n
    · rw [groupsAll rev measure _ (by omega) all] at ok ⊢
      exact (full _ s a ql cap (by omega) small all cc dq whereP bound atTree acc ok.1).weaken (by omega)
    have hb : treeAt R C q measure s.mem (s.mem (p+5)) b := atTree.2.2.2.2.2.2.2.1
    have hc : treeAt R C q measure s.mem (s.mem (p+6)) c := atTree.2.2.2.2.2.2.2.2
    have rb : Reads mode rev R C q measure b := fun p n s a _ _ sn cc dq wp bn tree acc ok=>ib p n s a sn cc dq wp bn tree acc ok
    have rc : Reads mode rev R C q measure c := fun p n s a _ _ sn cc dq wp bn tree acc ok=>ic p n s a sn cc dq wp bn tree acc ok
    cases rev with
    | false =>
      apply readFork _ b c s a rb rc ql cap (by omega) small (by omega) cc dq whereP bound atTree hb hc rfl rfl
        (by simp [height];omega) (by simp [height];omega) _ acc ok
      simp only [groups,zero,all,if_false,first,Bool.false_eq_true]
      by_cases cut : size b<n
      · rw [if_neg (by omega : ¬n ≤ size b),if_pos cut]
      · rw [if_pos (by omega : n ≤ size b),if_neg cut]
    | true =>
      apply readFork _ c b s a rc rb ql cap (by omega) small (by omega) cc dq whereP bound atTree hc hb rfl rfl
        (by simp [height];omega) (by simp [height];omega) _ acc ok
      simp only [groups,zero,all,if_false,first,if_true]
      by_cases cut : size c<n
      · rw [if_neg (by omega : ¬n ≤ size c),if_pos cut]
      · rw [if_pos (by omega : n ≤ size c),if_neg cut]

private theorem physical : NativeContextReadSpec := by
  constructor
  · intro mode rev R C q p n measure t s a ql cap small cc dq wp bound tree acc safe
    obtain ⟨cost,d,limit,run,frame,done,result⟩:=readTree mode rev R C q measure t p n s a ql cap small cc dq wp bound tree acc safe
    exact ⟨cost,d,limit,run,frame.inp,frame.out,done,result,frame.atCell⟩
  · intro mode rev
    have parent:=(native_parse_info_companion.1.2.2.2 mode)
    cases rev <;> dsimp only [NativeContextRead.program,NativeContextRead.step,absorb,NativeContextRead.address,first,Cmd.room,cell,pointer,Expr.need] <;> (repeat' first | exact parent | apply And.intro) <;> decide
private def orient {α : Type} (rev : Bool) (x : List α) := if rev then x.reverse else x
private theorem invol {α : Type} (rev : Bool) (x : List α) : orient rev (orient rev x)=x := by cases rev <;> simp [orient]
private theorem wordLen (decode : ℕ→ParseSymbol) (t : Bin) : (word decode t).length=size t := by induction t <;> simp_all [word,size]
private theorem orientLen {α : Type} (rev : Bool) (x : List α) : (orient rev x).length=x.length := by cases rev <;> simp [orient]
private theorem orientSlice (rev : Bool) (x : List ParseSymbol) (n : ℕ) : orient rev ((orient rev x).take n)=slice rev x n := by
  cases rev <;> simp [orient,slice,List.reverse_take]
private theorem groupsMap {α β : Type} (rev : Bool) (measure : Bin→α) (f : α→β) (t : Bin) (n : ℕ) :
    groups rev (fun a=>f (measure a)) t n = (groups rev measure t n).map f := by
  induction t generalizing n with
  | tip k id => by_cases h : n=0 <;> simp [groups,h]
  | fork deg a b ia ib => cases rev <;> simp only [groups,first,Bool.false_eq_true,if_false,if_true] <;> split <;> try rfl
                          all_goals split <;> try rfl
                          all_goals split <;> simp [ia,ib]
private theorem groupsNonempty (rev : Bool) (decode : ℕ→ParseSymbol) (t : Bin) (n : ℕ) :
    ∀ x∈groups rev (fun a=>orient rev (word decode a)) t n,x≠[] := by
  have actual (a : Bin) : orient rev (word decode a)≠[] := by intro h;have:=orientLen rev (word decode a);rw [h,wordLen] at this;have:=sizePos a;simp_all
  induction t generalizing n with
  | tip k id => by_cases h : n=0 <;> simp [groups,h,actual]
  | fork deg a b ia ib => cases rev <;> simp only [groups,first,Bool.false_eq_true,if_false,if_true] <;> split <;> try simp
                          all_goals split <;> try simp [actual]
                          all_goals split <;> try simp only [List.mem_cons,forall_eq_or_imp]
                          all_goals first | exact ia _ | exact ib _ | exact ⟨actual _,ia _⟩ | exact ⟨actual _,ib _⟩
private theorem takeFork {α : Type} (x y : List α) (n : ℕ) : (x++y).take n=if n ≤ x.length then x.take n else x++y.take (n-x.length) := by
  rw [List.take_append];split
  · rename_i h;rw [Nat.sub_eq_zero_of_le h,List.take_zero,List.append_nil]
  · rename_i h;rw [List.take_of_length_le (by omega : x.length ≤ n)]
private theorem groupsTake (rev : Bool) (decode : ℕ→ParseSymbol) (t : Bin) (n : ℕ) :
    (groups rev (fun a=>orient rev (word decode a)) t n).flatten=(orient rev (word decode t)).take n := by
  induction t generalizing n with
  | tip k id => cases rev <;> cases n <;> simp [groups,orient,word]
  | fork deg a b ia ib =>
    by_cases zero : n=0
    · rw [zero];cases rev <;> simp [groups]
    by_cases all : size (.fork deg a b) ≤ n
    · rw [List.take_of_length_le (by rw [orientLen,wordLen];exact all)]
      simp only [groups,zero,all,if_false,if_true,List.flatten_cons,List.flatten_nil,List.append_nil]
    cases rev with
    | false =>
      simp only [groups,zero,all,if_false,first,Bool.false_eq_true,orient,word]
      rw [takeFork,wordLen]
      split
      · exact ia _
      · rw [List.flatten_cons];exact congrArg (word decode a ++ ·) (ib _)
    | true =>
      simp only [groups,zero,all,if_false,first,if_true,orient,word,List.reverse_append]
      rw [takeFork,List.length_reverse,wordLen]
      split
      · exact ib _
      · rw [List.flatten_cons];exact congrArg ((word decode b).reverse ++ ·) (ia _)
open MeasuredParseEndpoints (Info info runPrefix)
private theorem parentsLimited (op : FragmentPass) (xs : List ParseSymbol) : (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    change (runLevel xs).length ≤ xs.length
    simp only [runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns];cases h : parseRuns xs with
      | nil => simp
      | cons a rest => obtain ⟨y,k⟩:=a;rw [h] at ih;by_cases eq : x=y <;> simp [eq] at * <;> omega
  | half L =>
    change (halfLevel L xs).length ≤ xs.length
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih => rw [halfLevel,if_pos hit];simp only [List.length_cons];omega
    | case4 x y xs miss ih => rw [halfLevel,if_neg miss];simp only [List.length_cons] at *;omega
private theorem prefixLimited (xs : List ParseSymbol) : runPrefix xs ≤ xs.length := (List.takeWhile_sublist _).length_le
private theorem rawReverse (xs : List ParseSymbol) : (fragmentSpelling xs.reverse).length=(fragmentSpelling xs).length := by
  simp [fragmentSpelling,List.length_flatMap]
private theorem cropBudget {R name xs ys} (budget : Budget R name xs) (sub : ys.Sublist xs) : Budget R name ys :=
  ⟨lt_of_le_of_lt sub.length_le budget.count,lt_of_le_of_lt (sub.flatMap ParseSymbol.spell).length_le budget.raw,
    fun _ h=>budget.names _ (sub.subset h),fun _ h _ j=>budget.faithful _ (sub.subset h) _ (sub.subset j)⟩
private theorem flipBudget {R name xs} (rev : Bool) (budget : Budget R name xs) : Budget R name (orient rev xs) := by
  cases rev with
  | false=>exact budget
  | true=>
    change Budget R name xs.reverse
    exact ⟨by simpa using budget.count,by simpa only [rawReverse] using budget.raw,fun _ h=>budget.names _ (by simpa using h),
      fun _ h _ j=>budget.faithful _ (by simpa using h) _ (by simpa using j)⟩
private theorem leftBudget {R name xs ys} (budget : Budget R name (xs++ys)) : Budget R name xs := cropBudget budget (List.sublist_append_left _ _)
private theorem rightBudget {R name xs ys} (budget : Budget R name (xs++ys)) : Budget R name ys := cropBudget budget (List.sublist_append_right _ _)
private theorem boundEnc {R : ℕ} (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) (big : 1<R) (budget : Budget R name xs) : Bounds R (numeric op name xs) := by
  have named (o : Option ParseSymbol) (mem : ∀u∈o,u∈xs) : ((o.map (fun x=>name x+1)).getD 0)<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>exact budget.names a (mem a rfl)
  have bit (o : Option ParseSymbol) : (o.map (flag op)).getD 0<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>cases op with
      | runs=>change 0<R;omega
      | half L=>change (if a∈L then 1 else 0)<R;split <;> omega
  have n:=budget.count
  have raw:=budget.raw
  have p:=parentsLimited op xs
  have lead:=prefixLimited xs
  have trail:=prefixLimited xs.reverse
  rw [List.length_reverse] at trail
  have f:=named xs.head? (fun _ h=>List.mem_of_mem_head? h)
  have l:=named xs.getLast? (fun _ h=>List.mem_of_mem_getLast? h)
  intro j hj
  simp only [numeric,NativeParseInfo.encode,info,Summary.words,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact bit _ | omega
private theorem joinedFits {R : ℕ} (op : FragmentPass) (name : ParseSymbol→ℕ) (x y : List ParseSymbol)
    (big : 1<R) (budget : Budget R name (x++y)) : fits R (numeric op name x) (numeric op name y) := by
  have nums:=budget.count
  have raw:=budget.raw
  rw [List.length_append] at nums
  simp only [fragmentSpelling,List.flatMap_append,List.length_append] at raw
  have pa:=parentsLimited op x
  have pb:=parentsLimited op y
  have la:=prefixLimited y
  have lb:=prefixLimited x.reverse
  rw [List.length_reverse] at lb
  exact ⟨boundEnc op name x big (leftBudget budget),boundEnc op name y big (rightBudget budget),nums,raw,by change (op.apply x).length+(op.apply y).length<R;omega,
    by change x.length+runPrefix y<R;omega,by change y.length+runPrefix x.reverse<R;omega⟩
private theorem oneMeaning {R : ℕ} (op : FragmentPass) (rev : Bool) (name : ParseSymbol→ℕ) (prev x : List ParseSymbol)
    (big : 1<R) (live : x≠[]) (budget : Budget R name (prev++x)) :
    let a:=optionalSummary op name (orient rev prev)
    let b:=numeric op name (orient rev x)
    safe (kind op) rev R a b ∧ add (kind op) rev a b=optionalSummary op name (orient rev (prev++x)) := by
  by_cases empty : prev=[]
  · subst prev;cases rev <;> simp [orient,optionalSummary,live,safe,add]
  cases rev with
  | false=>
    simp only [orient,Bool.false_eq_true,if_false,optionalSummary,empty,live,List.append_eq_nil_iff,and_self,safe,add,first,Option.some.injEq]
    exact ⟨joinedFits op name prev x big budget,native_parse_info_companion.2.2 op name prev x empty live budget.faithful⟩
  | true=>
    have b : Budget R name (x.reverse++prev.reverse) := by simpa [orient] using flipBudget true budget
    simp only [orient,if_true,List.reverse_append,optionalSummary,List.reverse_eq_nil_iff,empty,live,List.append_eq_nil_iff,
      and_self,if_false,safe,add,first,Option.some.injEq]
    exact ⟨joinedFits op name _ _ big b,native_parse_info_companion.2.2 op name _ _ (by simpa using live) (by simpa using empty) b.faithful⟩
private theorem foldMeaning {R} (op : FragmentPass) (rev : Bool) (name : ParseSymbol→ℕ) (blocks : List (List ParseSymbol))
    (prev : List ParseSymbol) (big : 1<R) (budget : Budget R name (prev++blocks.flatten)) (all : ∀x∈blocks,x≠[]) :
    let values:=blocks.map fun xs=>numeric op name (orient rev xs)
    let a:=optionalSummary op name (orient rev prev)
    enough (kind op) rev R values a ∧ result (kind op) rev values a=optionalSummary op name (orient rev (prev++blocks.flatten)) := by
  induction blocks generalizing prev with
  | nil=>simp [enough,result]
  | cons x xs ih=>
    have b : Budget R name ((prev++x)++xs.flatten) := by simpa only [List.flatten_cons,List.append_assoc] using budget
    obtain ⟨localOK,eq⟩:=oneMeaning op rev name prev x big (all _ (by simp)) (leftBudget b)
    obtain ⟨tailOK,tailEq⟩:=ih (prev++x) b (fun y hy=>all _ (by simp [hy]))
    dsimp only
    simp only [List.map_cons,List.flatten_cons,enough,result,List.foldl_cons]
    rw [eq]
    exact ⟨⟨localOK,tailOK⟩,by simpa only [List.append_assoc,result] using tailEq⟩
private theorem semantic (machine : NativeContextReadSpec) : SemanticContextReadSpec := by
  intro op rev R C q p n decode name t s ql cap small cc dq wp bound init atTree budget
  let blocks:=groups rev (fun tr=>orient rev (word decode tr)) t n
  have mapped : groups rev (fun tr=>numeric op name (word decode tr)) t n=blocks.map (fun x=>numeric op name (orient rev x)) := by
    simpa only [invol,blocks] using groupsMap rev (fun tr=>orient rev (word decode tr)) (fun x=>numeric op name (orient rev x)) t n
  have take : blocks.flatten=(orient rev (word decode t)).take n := groupsTake _ _ _ _
  have within : Budget R name ([]++blocks.flatten) := by rw [List.nil_append,take];exact cropBudget (flipBudget rev budget) (List.take_sublist _ _)
  obtain ⟨safe,eq⟩:=foldMeaning op rev name blocks [] (by omega : 1<R) within (groupsNonempty _ _ _ _)
  have empty : optionalSummary op name (orient rev [])=none := by cases rev <;> simp [optionalSummary,orient]
  rw [empty,←mapped] at safe eq
  rw [List.nil_append,take,orientSlice] at eq
  obtain ⟨k,d,kh,run,inp,out,z,acc,frame⟩:=machine.1 (kind op) rev R C q p n _ t s none ql cap small cc dq wp bound atTree init safe
  rw [eq] at acc
  exact ⟨k,d,kh,run,inp,out,z,acc,frame⟩

theorem solution : NativeContextReadSpec ∧ SemanticContextReadSpec := by
  exact ⟨physical,semantic physical⟩

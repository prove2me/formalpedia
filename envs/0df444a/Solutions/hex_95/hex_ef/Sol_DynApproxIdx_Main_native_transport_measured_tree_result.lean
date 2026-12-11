-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_measured_tree_result
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:51.177622+00:00
-- url     : https://prove2.me/submissions/e9bb9524-d62e-4622-b0fb-a195f2dd5d5b

import Definitions.hex_04.hex_e1.Def_DynApproxIdx_Main_NativeTransportMeasuredResult

open DynApproxIdx.Main DynApproxIdx.Main.NativeCompiledParseEdit DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
private theorem facts {a : Arena} (ok : Enough a) :
    a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ a.C+32*a.limit+32 ≤ a.jobs ∧ a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R := ok
private theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
private theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    ∀u,SignatureArena.placed B R hi m p u → t=u := by
  induction t generalizing p with
  | tip k id=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip key n=>
      have other:=(header _ found).2.2
      have n1 : m (p+1)=id := row 1
      have n2 : m (p+1)=n :=other 1
      have e1 : m (p+2)=(NativeOrderedLookup.parts k).1 := row 2
      have e2 : m (p+2)=(NativeOrderedLookup.parts key).1 :=other 2
      have f1 : m (p+3)=(NativeOrderedLookup.parts k).2.1 := row 3
      have f2 : m (p+3)=(NativeOrderedLookup.parts key).2.1 :=other 3
      have g1 : m (p+4)=(NativeOrderedLookup.parts k).2.2 := row 4
      have g2 : m (p+4)=(NativeOrderedLookup.parts key).2.2 :=other 4
      obtain rfl : k=key := keys_unique (Prod.ext (e1.symm.trans e2) (Prod.ext (f1.symm.trans f2) (g1.symm.trans g2)))
      rw [n1.symm.trans n2]
    | fork ar a b=>have x : m p=0 :=row 0;have y : m p=1 :=(header _ found).2.2 0;omega
  | fork ar a b ia ib=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip k n=>have x : m p=1 :=row 0;have y : m p=0 :=(header _ found).2.2 0;omega
    | fork n x y=>
      have l:=ia s.2.2.2.1 x found.2.2.2.1
      have r:=ib s.2.2.2.2 y found.2.2.2.2
      have e : m (p+7)=ar := row 7;have f : m (p+7)=n :=(header _ found).2.2 7
      rw [l,r,e.symm.trans f]

private theorem place_copy {B R top later : ℕ} {m m' : ℕ→ℕ} {p : ℕ} (t : Bin) (heap : placed B R top m p t) (grow : top ≤ later)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : placed B R later m' p t := by
  induction t generalizing p with
  | tip k id=>
    obtain ⟨lo,hi,row,rest⟩:=heap
    refine ⟨lo,by omega,?_,rest⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega)];exact row j
  | fork ar a b ia ib=>
    obtain ⟨lo,hi,row,ls,rs⟩:=heap
    have l:=same (p+5) (by omega) (by omega);have r:=same (p+6) (by omega) (by omega)
    refine ⟨lo,by omega,?_,by rw [l];exact ia ls,by rw [r];exact ib rs⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),l,r];exact row j

private theorem nodes_copy {B R top : ℕ} {p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : nodes m' p t=nodes m p t := by
  induction t generalizing p with
  | tip _ _=>rfl
  | fork ar a b ia ib=>
    have H:=header _ heap
    simp only [nodes,same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),ia heap.2.2.2.1,ib heap.2.2.2.2]
private theorem rec_copy {mode : Pass} {B R top C p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (rec : atRecord mode C m p t) (source : ∀j,128 ≤ j → j<top → m' j=m j)
    (slots : ∀j,1 ≤ j → j ≤ 18 → m' (base C p+j)=m (base C p+j)) : atRecord mode C m' p t := by
  have P:=header t heap
  refine ⟨?_,?_⟩
  · intro j;have sz:=j.isLt
    have id : viewPtr C p+j=base C p+(1+j) := by unfold viewPtr;omega
    rw [source (p+5) (by omega) (by omega),source (p+6) (by omega) (by omega),id,slots _ (by omega) (by omega),←id];exact rec.1 j
  · intro j hi
    have size : j<9 := hi
    have id : base C p+10+j=base C p+(10+j) := by omega
    rw [id,slots _ (by omega) (by omega),←id];exact rec.2 j hi

private theorem kids_copy {B R top p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    {done later : Finset ℕ} (child : children m p done t) (incl : done ⊆ later)
    (source : ∀j,128 ≤ j → j<top → m' j=m j) : children m' p later t := by
  cases t with
  | tip _ _=>trivial
  | fork ar a b=>
    have H:=header _ heap
    change m' (p+5)∈later ∧ m' (p+6)∈later
    rw [source _ (by omega) (by omega),source _ (by omega) (by omega)]
    exact ⟨incl child.1,incl child.2⟩

private theorem priorHealthy {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (slots : ∀p,p<lo → ∀j,1 ≤ j → j ≤ 18 → m' (base a.C p+j)=m (base a.C p+j)) :
    ∀p∈done,∃t,placed a.B a.R hi m' p t ∧ atRecord mode a.C m' p t ∧ children m' p done t := by
  intro p h;obtain ⟨t,heap,rec,c⟩:=health.1 p h;have P:=header t heap
  exact ⟨t,place_copy t heap grow source,rec_copy t heap rec source (slots p (by omega)),kids_copy t heap c (fun _ x=>x) source⟩

private theorem healthy_keep {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (limit : lo ≤ a.limit)
    (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (allPlane : ∀p,p<a.limit → ∀j,j<20 → m' (base a.C p+j)=m (base a.C p+j)) : Healthy mode a hi m' done := by
  refine ⟨priorHealthy health grow source (fun p hp j low high=>allPlane p (by omega) _ (by omega)),?_,?_⟩
  · intro p hp;exact (allPlane p hp 0 (by decide)).trans (health.2.1 p hp)
  · intro p start hp;exact (allPlane p hp 19 (by decide)).trans (health.2.2 p (by omega) hp)
private theorem opt_at {B R before after : ℕ} (x : Table) (r t : ℕ) {s d : NatState} (source : optionPlaced B R before s r x) (grow : before ≤ after)
    (rootEq : d.mem t=s.mem r) (same : ∀j,128 ≤ j → j<before → d.mem j=s.mem j) : optionPlaced B R after d t x := by
  cases x with
  | none=>exact rootEq.trans source
  | some z=>change placed B R after d.mem (d.mem t) _;rw [rootEq];exact place_copy _ source grow same

private theorem keptLookup {mode : Pass} {a : Arena} {top p : ℕ} {m n : ℕ→ℕ} {done : Finset ℕ}
    (en : Enough a) (capacity : top≤a.limit) (tree : Bin) (physical : placed a.B a.R top m p tree)
    (healthy : Healthy mode a top m done) (root : p∈done)
    (before : MeasuredAnchorRAMLookup.stored a.R m (viewPtr a.C p) (weighted tree))
    (same : ∀j,128 ≤ j → j<a.jobs → n j=m j) :
    MeasuredAnchorRAMLookup.stored a.R n (viewPtr a.C p) (weighted tree) := by
  induction tree generalizing p with
  | tip k id =>
    have pAt:=header _ physical
    have dLim := (facts en).2.2.2.1
    have cLow := (facts en).2.2.1
    have memEq (i : ℕ) (hi : i≤8) : n (viewPtr a.C p+i)=m (viewPtr a.C p+i) := by
      unfold viewPtr base
      exact same _ (by omega) (by omega)
    obtain ⟨⟨low,high,get⟩,tag,fst,snd,ef,es⟩:=before
    refine ⟨⟨low,high,?_⟩,(memEq 0 (by decide)).trans tag,(memEq 4 (by decide)).trans fst,
      (memEq 5 (by decide)).trans snd,ef,es⟩
    intro axis
    have le : 5+axis.field≤8 := by cases axis <;> decide
    refine ⟨?_,(get axis).2⟩
    rw [Nat.add_assoc,memEq _ le,←Nat.add_assoc]
    exact (get axis).1
  | fork deg aTree bTree ia ib =>
    have pAt:=header _ physical
    have dLim := (facts en).2.2.2.1
    have cLow := (facts en).2.2.1
    have memEq (i : ℕ) (hi : i≤8) : n (viewPtr a.C p+i)=m (viewPtr a.C p+i) := by
      unfold viewPtr base
      exact same _ (by omega) (by omega)
    obtain ⟨x,seen,rec,children⟩:=healthy.1 p root
    obtain rfl:=unique_shape _ physical x seen
    obtain ⟨⟨low,high,get⟩,tag,left,lh,rh⟩:=before
    have kids : m (viewPtr a.C p+4)=viewPtr a.C (m (p+5)) ∧ m (viewPtr a.C p+5)=viewPtr a.C (m (p+6)) := by
      exact ⟨rec.1 4,rec.1 5⟩
    refine ⟨⟨low,high,?_⟩,(memEq 0 (by decide)).trans tag,fun axis=>(memEq (axis.field) ?_).trans (left axis),?_,?_⟩
    · intro axis
      have le : 5+axis.field≤8 := by cases axis <;> decide
      refine ⟨?_,(get axis).2⟩
      rw [Nat.add_assoc,memEq _ le,←Nat.add_assoc]
      exact (get axis).1
    · cases axis <;> decide
    · rw [memEq 4 (by decide),kids.1]
      exact ia physical.2.2.2.1 children.1 (kids.1 ▸ lh)
    · rw [memEq 5 (by decide),kids.2]
      exact ib physical.2.2.2.2 children.2 (kids.2 ▸ rh)

theorem solution : NativeTransportMeasuredResult.Spec := by
  intro mode a top words x done s d en cap result counter rootEq heap
  obtain ⟨cursor,source,root,health,out⟩:=result
  have H:=facts en
  have sourceEq (i : ℕ) (lo : 128 ≤ i) (hi : i<top+words) : d.mem i=s.mem i := heap _ lo (by omega)
  have planeEq (p : ℕ) (hi : p<a.limit) (j : ℕ) (hj : j<20) : d.mem (base a.C p+j)=s.mem (base a.C p+j) := by
    unfold base
    exact heap _ (by omega) (by omega)
  refine ⟨counter.trans cursor,opt_at x 54 54 source le_rfl rootEq sourceEq,?_,
    healthy_keep health le_rfl cap sourceEq planeEq,?_⟩
  · cases x with
    | none=>trivial
    | some t=>change d.mem 54∈done;rw [rootEq];exact root
  · cases x with
    | none=>exact rootEq.trans out
    | some t=>
      unfold lookupReady
      rw [rootEq]
      have ptr := (header _ source).2.1
      refine ⟨keptLookup en cap (encode t) source health root out.1 heap,?_⟩
      intro i hi
      have n : i<9 := hi
      rw [Nat.add_assoc,planeEq (s.mem 54) (by omega) (10+i) (by omega),←Nat.add_assoc]
      exact out.2 i hi

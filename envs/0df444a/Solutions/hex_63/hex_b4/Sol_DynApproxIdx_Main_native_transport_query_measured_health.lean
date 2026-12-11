-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_query_measured_health
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:34:13.940947+00:00
-- url     : https://prove2.me/submissions/b4bf4ac5-bd97-487f-b662-416ae446bded

import Definitions.hex_09.hex_b2.Def_DynApproxIdx_Main_NativeTransportQueryMeasuredHealth
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.SignatureProvenance (roots)
set_option maxHeartbeats 2600000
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

private theorem rec_copy {mode : Pass} {B R top C p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (rec : atRecord mode C m p t) (source : ∀j,128 ≤ j → j<top → m' j=m j)
    (slots : ∀j,1 ≤ j → j ≤ 18 → m' (base C p+j)=m (base C p+j)) : atRecord mode C m' p t := by
  have P:=header t heap
  refine ⟨?_,?_⟩
  · intro j;have sz:=j.isLt
    have id : viewPtr C p+j=base C p+(1+j) := by unfold viewPtr;omega
    rw [source (p+5) (by omega) (by omega),source (p+6) (by omega) (by omega),id,slots _ (by omega) (by omega),←id];exact rec.1 j
  · intro j hi
    have size : j < 9 := hi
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


private theorem descendants {mode : Pass} {a : Arena} {lo p : ℕ} {m : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (t : Bin) (physical : placed a.B a.R lo m p t) (root : p∈done) :
    ∀q∈roots m p t,q∈done := by
  induction t generalizing p with
  | tip k id =>
    intro q hq
    have eq : q=p := by simpa [roots] using hq
    exact eq.symm ▸ root
  | fork deg l r ihL ihR =>
    obtain ⟨t,tHeap,_,sub⟩:=health.1 p root
    obtain rfl := unique_shape _ physical t tHeap
    change m (p+5)∈done ∧ m (p+6)∈done at sub
    intro q hq
    simp only [roots,Finset.mem_insert,Finset.mem_union] at hq
    rcases hq with rfl|left|right
    · exact root
    · exact ihL physical.2.2.2.1 sub.1 q left
    · exact ihR physical.2.2.2.2 sub.2 q right

theorem solution : NativeTransportQueryMeasuredHealth.Spec := by
  intro mode a start lo hi done s d health grow limit floor kept plane
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨t,physical,record,child⟩:=health.1 p hp
    have within := (header t physical).2.1
    have tScope q (hq : q∈roots s.mem p t) : start ≤ q := floor q (descendants health t physical hp q hq)
    have image : NativeSignatureReachabilityTransport.Frames s.mem d.mem (roots s.mem p t) := by
      intro q hq z hz
      have ⟨_,cap⟩:=native_transport_signature_reachable_records.2.1 a.B a.R lo p s.mem t physical q hq
      exact kept _ (by have := tScope q hq;omega) (by omega)
    have after := (native_transport_signature_reachable_records.1 a.B a.R lo start a.B hi p s.mem d.mem t
      physical le_rfl grow tScope image).1
    have keys (j : ℕ) (hj : j < 13) : d.mem (p+j)=s.mem (p+j) := kept _ (by have := floor p hp;omega) (by omega)
    refine ⟨t,after,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro j
        have eq : viewPtr a.C p+j=base a.C p+(1+j) := by unfold viewPtr;omega
        rw [keys 5 (by decide),keys 6 (by decide),eq,plane p (by omega) _ (by have:=j.isLt;omega),←eq]
        exact record.1 j
      · intro j hj
        have bj : j < 9 := hj
        have eq : base a.C p+10+j=base a.C p+(10+j) := by omega
        rw [eq,plane p (by omega) _ (by omega),←eq]
        exact record.2 j hj
    · cases t with
      | tip=>trivial
      | fork n x y=>
        change d.mem (p+5)∈done ∧ d.mem (p+6)∈done
        rwa [keys 5 (by decide),keys 6 (by decide)]
  · intro p h
    exact (plane p h 0 (by decide)).trans (health.2.1 p h)
  · intro p h bound
    exact (plane p bound 19 (by decide)).trans (health.2.2 p (by omega) bound)

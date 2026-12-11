-- Prove2me | solution 1 for DynApproxIdx.Main.native_tree_nodes_placed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:08:02.217449+00:00
-- url     : https://prove2.me/submissions/b6f975a7-668f-4db4-8059-5038976c7c6d

import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

open DynApproxIdx.Main DynApproxIdx.Main.NativeTreeNodesDone
open DynApproxIdx.Main.SignatureArena (Bin placed)

theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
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

theorem nodes (mode : NativeNumericFormation.Pass) (a : NativeMeasuredSplice.Arena) (top : ℕ) (m : ℕ → ℕ) (done : Finset ℕ)
    (healthy : NativeMeasuredSplice.Healthy mode a top m done) :
    ∀ (b : Bin) (q : ℕ),q∈done → placed a.B a.R top m q b → ∀ p∈SignatureProvenance.roots m q b,p∈done := by
  intro b
  induction b with
  | tip k n =>
    intro q hq _ p hp
    simp [SignatureProvenance.roots] at hp
    subst hp;exact hq
  | fork ar l r il ir =>
    intro q hq pl p hp
    obtain ⟨t',pl',_,ch⟩:=healthy.1 q hq
    obtain rfl:=unique_shape _ pl t' pl'
    simp only [NativeCompanionReplay.children] at ch
    simp [SignatureProvenance.roots] at hp
    rcases hp with hp|hp|hp
    · subst hp;exact hq
    · exact il _ ch.1 pl.2.2.2.1 p hp
    · exact ir _ ch.2 pl.2.2.2.2 p hp

theorem solution : NativeTreeNodesDone.Spec := by
  intro mode a top done s r x healthy root placedX p hp
  cases x with
  | none => simp [SignatureProvenance.optional] at hp
  | some t =>
    simp only [SignatureProvenance.optional] at hp
    simp only [NativeMeasuredSplice.rootReady] at root
    simp only [SignatureArena.optionPlaced] at placedX
    exact nodes mode a top s.mem done healthy _ _ root placedX p hp

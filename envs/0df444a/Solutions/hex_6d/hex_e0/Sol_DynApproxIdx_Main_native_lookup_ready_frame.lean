-- Prove2me | solution 1 for DynApproxIdx.Main.native_lookup_ready_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:03:11.060131+00:00
-- url     : https://prove2.me/submissions/72dc0f34-90ba-4d80-a1a3-6e74ff9df69c

import Definitions.hex_ca.hex_cb.Def_DynApproxIdx_Main_NativeLookupReadyFrame

open DynApproxIdx.Main DynApproxIdx.Main.NativeLookupReadyFrame
open DynApproxIdx.Main.MeasuredAnchorRAMLookup (stored Axis)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base viewPtr)

theorem axisFieldLe (axis : Axis) : axis.field ≤ 3 := by cases axis <;> simp [Axis.field]

theorem storedFrame (R : ℕ) (m n : ℕ→ℕ) (S : Set ℕ) (agree : ∀ q∈S,∀ k≤8,n (q+k)=m (q+k))
    (closed : ∀ q∈S,m q=1 → m (q+4)∈S ∧ m (q+5)∈S) :
    ∀ (t : MeasuredAnchorRAMLookup.Tree) (p : ℕ),p∈S → stored R m p t → stored R n p t := by
  intro t
  induction t with
  | leaf x =>
    intro p hp h
    rw [stored] at h ⊢
    obtain ⟨⟨lo,hi,ws⟩,h0,h4,h5,f1,f2⟩:=h
    refine ⟨⟨lo,hi,fun axis=>?_⟩,?_,?_,?_,f1,f2⟩
    · have := agree p hp (5+axis.field) (by have := axisFieldLe axis;omega)
      rw [← add_assoc] at this;rw [this];exact ws axis
    · have := agree p hp 0 (by omega);simp at this;rw [this];exact h0
    · rw [agree p hp 4 (by omega)];exact h4
    · rw [agree p hp 5 (by omega)];exact h5
  | fork l r ihl ihr =>
    intro p hp h
    rw [stored] at h ⊢
    obtain ⟨⟨lo,hi,ws⟩,h0,hf,sl,sr⟩:=h
    obtain ⟨cl,cr⟩:=closed p hp h0
    refine ⟨⟨lo,hi,fun axis=>?_⟩,?_,fun axis=>?_,?_,?_⟩
    · have := agree p hp (5+axis.field) (by have := axisFieldLe axis;omega)
      rw [← add_assoc] at this;rw [this];exact ws axis
    · have := agree p hp 0 (by omega);simp at this;rw [this];exact h0
    · rw [agree p hp axis.field (by have := axisFieldLe axis;omega)];exact hf axis
    · rw [agree p hp 4 (by omega)];exact ihl _ cl sl
    · rw [agree p hp 5 (by omega)];exact ihr _ cr sr

theorem solution : NativeLookupReadyFrame.Spec := by
  intro mode a top m n done r x healthy root ready hr agree
  cases x with
  | none =>
    simp only [NativeMeasuredSplice.lookupReady] at ready ⊢
    rw [hr];exact ready
  | some t =>
    simp only [NativeMeasuredSplice.lookupReady,NativeMeasuredSplice.rootReady] at ready root ⊢
    obtain ⟨st,sm⟩:=ready
    rw [hr]
    let S : Set ℕ:={v | ∃ q∈done,v=viewPtr a.C q}
    have agreeS : ∀ q∈S,∀ k≤8,n (q+k)=m (q+k) := by
      rintro _ ⟨q,hq,rfl⟩ k hk
      have := agree q hq (1+k) (by omega)
      simp only [viewPtr];rw [add_assoc];exact this
    have closedS : ∀ q∈S,m q=1 → m (q+4)∈S ∧ m (q+5)∈S := by
      rintro _ ⟨q,hq,rfl⟩ h1
      obtain ⟨t',_,⟨rec,_⟩,ch⟩:=healthy.1 q hq
      have r0 := rec ⟨0,by norm_num⟩
      have r4 := rec ⟨4,by norm_num⟩
      have r5 := rec ⟨5,by norm_num⟩
      cases t' with
      | tip k id =>
        simp [MeasuredSpliceCompanion.weighted,MeasuredAnchorArena.fields] at r0
        omega
      | fork ar b c =>
        simp [MeasuredSpliceCompanion.weighted,MeasuredAnchorArena.fields] at r4 r5
        exact ⟨⟨_,ch.1,r4⟩,⟨_,ch.2,r5⟩⟩
    refine ⟨storedFrame a.R m n S agreeS closedS _ _ ⟨_,root,rfl⟩ st,?_⟩
    intro i hi
    have := sm i hi
    rw [← this]
    have := agree (m r) root (10+i) (by simp [NativeParseInfo.Summary.words] at hi;omega)
    rw [← add_assoc] at this;exact this

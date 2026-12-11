-- Prove2me | solution 1 for DynApproxIdx.Main.dyadic_catch_up_chronological_coordinate_edits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:50:34.295564+00:00
-- url     : https://prove2.me/submissions/199558ba-e472-4cce-b1ea-d15da133ac68

import Definitions.hex_f4.hex_b3.Def_DynApproxIdx_Main_DyadicEditCatchup

open DynApproxIdx.Main.DyadicEditCatchup

private theorem queuedSize {α : Type} (q : List α) (new : Option α) :
    (queued q new).length ≤ q.length+1 := by cases new <;> simp [queued]

private theorem next {α β : Type} (runEdit : β → α → β) (s : State α β) (new : Option α) :
    visible runEdit (serve runEdit s new)=new.toList.foldl runEdit (visible runEdit s) ∧
    (serve runEdit s new).pending.length ≤ s.pending.length-1 := by
  constructor
  · have merge : ((queued s.pending new).take 2)++((queued s.pending new).drop 2)=queued s.pending new :=
      List.take_append_drop _ _
    unfold visible serve
    dsimp only
    rw [←List.foldl_append,merge]
    simp [queued]
  · have extra := queuedSize s.pending new
    simp only [serve,List.length_drop]
    omega

theorem solution : DynApproxIdx.Main.DyadicEditCatchup.Spec := by
  refine ⟨?_,fun _ _=>next,?_⟩
  · intro α β runEdit s incoming built
    dsimp only [built]
    induction incoming generalizing s with
    | nil => simp [follow]
    | cons h t ih =>
      have bound := queuedSize s.pending h
      have ⟨current,len,view⟩:=ih (record s h)
      have logical : visible runEdit (record s h)=h.toList.foldl runEdit (visible runEdit s) := by
        simp [visible,record,queued,List.foldl_append]
      refine ⟨current,?_,?_⟩
      · simp only [List.foldl_cons,List.length_cons]
        change (t.foldl record (record s h)).pending.length ≤ _
        change (t.foldl record (record s h)).pending.length ≤ (queued s.pending h).length+t.length at len
        omega
      · simpa only [List.foldl_cons,follow,logical] using view
  · intro α β runEdit s incoming repaired
    dsimp only [repaired]
    induction incoming generalizing s with
    | nil =>
      simp only [List.foldl_nil,List.length_nil,Nat.sub_zero,le_refl,follow,true_and]
      intro h
      have none : s.pending=[] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨none,by simp [visible,none]⟩
    | cons h t ih =>
      obtain ⟨work,budget⟩:=next runEdit s h
      obtain ⟨length,view,_⟩:=ih (serve runEdit s h)
      have left : (t.foldl (serve runEdit) (serve runEdit s h)).pending.length ≤ s.pending.length-(h::t).length := by
        simp only [List.length_cons]
        omega
      refine ⟨left,?_,?_⟩
      · simpa only [List.foldl_cons,follow,work] using view
      · intro exhausted
        have none : (t.foldl (serve runEdit) (serve runEdit s h)).pending=[] := List.length_eq_zero_iff.mp (by omega)
        refine ⟨none,?_⟩
        calc
          _ = visible runEdit (t.foldl (serve runEdit) (serve runEdit s h)) := by simp [visible,none]
          _ = _ := by simpa only [follow,List.foldl_cons,work] using view

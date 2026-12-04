-- Prove2me | solution 1 for FixedMachinePrec.monotone_promotion_history
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-04T14:39:47.313004+00:00
-- url     : https://prove2.me/submissions/0e62982e-c3d2-4a6c-898b-3f3240f15c05

import Theorems.hex_c0.hex_9f.Thm_FixedMachinePrec_triggered_separator_endpoint

open FixedMachinePrec

/-- The promotion pass records the actual cutoff with each retained endpoint.
Unlike an existential cutoff on each unlabelled edge, these labels are strictly
increasing, so the first causal promotion precedes every later child cutoff. -/
theorem solution {N m : ℕ}
    (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (W : Finset (Fin N)) (pri : List (Fin N)) (priority : IsPriorityList p W pri)
    (S : List (Finset (Fin N))) (normalized : IsNormalized p m W pri S)
    (lo hi : ℕ) (order : lo ≤ hi) (bound : hi ≤ W.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ W, p x y → y ∈ ext)
    (start : priorityPrefix pri lo ⊆ ext) :
    let sep := fun k t => if t=0 then priorityPrefix pri k ⊆ ext
      else Separates p S (priorityPrefix pri k) t
    let link := fun a b : ℕ × ℕ => sep b.2 a.1 ∧ sep b.2 b.1 ∧
      (∃ e ∈ S.getD (b.1-1) ∅, ∀ y ∈ W \ priorityPrefix pri b.2, ¬p y e) ∧
      (∃ j ∈ priorityPrefix pri (b.2+1) \ priorityPrefix pri b.2,
        a.1 < localTime S j ∧ localTime S j ≤ b.1 ∧
        j ∉ (if a.1=0 then ext else succCone p (S.getD (a.1-1) ∅)))
    ∃ events : List (ℕ × ℕ), ∃ last : ℕ × ℕ,
      ((0,lo)::events).Pairwise (fun a b => a.1 < b.1) ∧
      events.Pairwise (fun a b => a.2 < b.2) ∧
      ((0,lo)::events).IsChain link ∧
      (∀ e ∈ events, lo ≤ e.2 ∧ e.2 < hi ∧ 1 ≤ e.1 ∧ e.1 ≤ S.length) ∧
      ((0,lo)::events).getLast? = some last ∧ sep hi last.1 := by
  classical
  let sep := fun k t => if t=0 then priorityPrefix pri k ⊆ ext
    else Separates p S (priorityPrefix pri k) t
  let link := fun a b : ℕ × ℕ => sep b.2 a.1 ∧ sep b.2 b.1 ∧
    (∃ e ∈ S.getD (b.1-1) ∅, ∀ y ∈ W \ priorityPrefix pri b.2, ¬p y e) ∧
    (∃ j ∈ priorityPrefix pri (b.2+1) \ priorityPrefix pri b.2,
      a.1 < localTime S j ∧ localTime S j ≤ b.1 ∧
      j ∉ (if a.1=0 then ext else succCone p (S.getD (a.1-1) ∅)))
  let Good (d : ℕ) (events : List (ℕ × ℕ)) :=
    ((0,lo)::events).Pairwise (fun a b => a.1 < b.1) ∧
    events.Pairwise (fun a b => a.2 < b.2) ∧ ((0,lo)::events).IsChain link ∧
    ∀ e ∈ events, lo ≤ e.2 ∧ e.2 < lo+d ∧ 1 ≤ e.1 ∧ e.1 ≤ S.length
  have build (d : ℕ) (bd : lo+d ≤ hi) :
      ∃ events last, Good d events ∧ ((0,lo)::events).getLast? = some last ∧ sep (lo+d) last.1 := by
    induction d with
    | zero => exact ⟨[],(0,lo),⟨by simp,by simp,by simp,by simp⟩,rfl,start⟩
    | succ d ih =>
      obtain ⟨events,last,g,ending,separated⟩ := ih (by omega)
      obtain ⟨t,move,old,new,spare,trigger⟩ := triggered_separator_endpoint m p hp W pri priority
        S normalized (lo+d) last.1 (by omega) ext up separated
      rcases move.eq_or_lt with same | strict
      · have result : sep (lo+(d+1)) last.1 := by simpa only [← same,Nat.add_assoc] using new
        refine ⟨events,last,⟨g.1,g.2.1,g.2.2.1,?_⟩,ending,result⟩
        intro e he
        obtain ⟨lower,upper,positive,range⟩ := g.2.2.2 e he
        exact ⟨lower,by omega,positive,range⟩
      · let event : ℕ × ℕ := (t,lo+d)
        have edge : link last event := ⟨separated,old,spare strict,trigger strict⟩
        have nz : t ≠ 0 := by omega
        have actual : Separates p S (priorityPrefix pri (lo+d)) t := by
          simpa only [sep,if_neg nz] using old
        have beforeLast (e : ℕ × ℕ) (he : e ∈ (0,lo)::events) : e.1 ≤ last.1 := by
          obtain ⟨i,il,rfl⟩ := List.mem_iff_getElem.mp he
          have final : ((0,lo)::events)[((0,lo)::events).length-1] = last := by
            simpa [List.getLast?_eq_getElem?] using ending
          rw [← final]
          by_cases eq : i = ((0,lo)::events).length-1
          · simp [eq]
          · exact (List.pairwise_iff_getElem.mp g.1 _ _ il (by simp) (by omega)).le
        refine ⟨events++[event],event,⟨?_,?_,?_,?_⟩,?_,new⟩
        · change (((0,lo)::events) ++ [event]).Pairwise (fun a b => a.1 < b.1)
          apply List.pairwise_append.mpr
          refine ⟨g.1,by simp,?_⟩
          intro e he f hf
          obtain rfl := List.mem_singleton.mp hf
          exact (beforeLast e he).trans_lt strict
        · apply List.pairwise_append.mpr
          refine ⟨g.2.1,by simp,?_⟩
          intro e he f hf
          obtain rfl := List.mem_singleton.mp hf
          exact (g.2.2.2 e he).2.1
        · exact g.2.2.1.append (by simp) (by simpa [ending] using edge)
        · intro e he
          rcases List.mem_append.mp he with existing | fresh
          · obtain ⟨lower,upper,positive,range⟩ := g.2.2.2 e existing
            exact ⟨lower,by omega,positive,range⟩
          · obtain rfl := List.mem_singleton.mp fresh
            exact ⟨by dsimp [event];omega,by dsimp [event];omega,actual.2.1,actual.2.2.1⟩
        · exact List.getLast?_append_cons ((0,lo)::events) event []
  obtain ⟨events,last,g,ending,final⟩ := build (hi-lo) (by omega)
  have arithmetic : lo+(hi-lo)=hi := by omega
  refine ⟨events,last,g.1,g.2.1,g.2.2.1,?_,ending,?_⟩
  · simpa only [arithmetic] using g.2.2.2
  · simpa only [arithmetic] using final


-- Prove2me | solution 1 for Makespan3.busy_before_unlocked
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T21:44:07.503875+00:00
-- url     : https://prove2.me/submissions/887ce7b4-517a-403c-a962-3310e16b1253

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

open Makespan3

namespace Makespan3.BusyProof

/-- Bookkeeping invariant of reachable states. -/
structure Inv {n : ℕ} (I : Instance n) (s : State n) (past : List (Event n)) : Prop where
  pendingNodup : s.pending.Nodup
  pastNotPending : ∀ ev ∈ past, ev.job ∉ s.pending
  pastNodup : (past.map Event.job).Nodup
  lockNonneg : 0 ≤ s.lockEnd
  pastBeforeLock : ∀ ev ∈ past, ev.time ≤ s.lockEnd
  readyWitness : ∀ m, s.ready m = 0 ∨
    ∃ ev ∈ past, ev.machine = m ∧ finish I ev = s.ready m

theorem inv_init {n : ℕ} (I : Instance n) : Inv I (initial n) [] where
  pendingNodup := List.nodup_finRange n
  pastNotPending := by simp
  pastNodup := by simp
  lockNonneg := le_refl 0
  pastBeforeLock := by simp
  readyWitness := fun _ => Or.inl rfl

theorem inv_step {n : ℕ} (r : LockRule) (hr : ∀ (n : ℕ) (I : Instance n) k h t j, 0 ≤ r n I k h t j)
    (I : Instance n) (hI : Valid I) {s : State n} {past : List (Event n)} {e : Event n}
    (h : Inv I s past) (he : LegalChoice I s e) :
    Inv I (afterDispatch r I s e) (e :: past) := by
  have hlock : e.time ≤ (afterDispatch r I s e).lockEnd := by
    show e.time ≤ e.time + r n I s.count (component s e.time) e.time e.job * I.size e.job
    have h1 := hr n I s.count (component s e.time) e.time e.job
    have h2 := (hI.2 e.job).2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.pendingNodup.erase e.job
  · intro ev hev
    show ev.job ∉ s.pending.erase e.job
    rcases List.mem_cons.1 hev with rfl | hev
    · exact h.pendingNodup.not_mem_erase
    · intro hmem
      exact h.pastNotPending ev hev (List.mem_of_mem_erase hmem)
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.pastNodup⟩
    intro hmem
    obtain ⟨ev, hev, hj⟩ := List.mem_map.1 hmem
    exact h.pastNotPending ev hev (hj ▸ he.pending)
  · exact le_trans h.lockNonneg (le_trans he.lockExpired hlock)
  · intro ev hev
    rcases List.mem_cons.1 hev with rfl | hev
    · exact hlock
    · exact le_trans (h.pastBeforeLock ev hev) (le_trans he.lockExpired hlock)
  · intro m
    show (if m = e.machine then finish I e else s.ready m) = 0 ∨
      ∃ ev ∈ e :: past, ev.machine = m ∧
        finish I ev = (if m = e.machine then finish I e else s.ready m)
    by_cases hm : m = e.machine
    · subst hm
      exact Or.inr ⟨e, List.mem_cons_self .., rfl, by simp⟩
    · simp only [hm, if_false]
      rcases h.readyWitness m with h0 | ⟨ev, hev, hmach, hfin⟩
      · exact Or.inl h0
      · exact Or.inr ⟨ev, List.mem_cons_of_mem _ hev, hmach, hfin⟩

theorem inv_of_reachable {n : ℕ} (r : LockRule)
    (hr : ∀ (n : ℕ) (I : Instance n) k h t j, 0 ≤ r n I k h t j)
    (I : Instance n) (hI : Valid I) {s : State n} {past : List (Event n)}
    (h : Reachable r I s past) : Inv I s past := by
  induction h with
  | init => exact inv_init I
  | step _ choose ih => exact inv_step r hr I hI ih choose

end Makespan3.BusyProof

theorem solution : Makespan3.BusyBeforeUnlocked := by
  unfold Makespan3.BusyBeforeUnlocked
  intro r hr n I hI s past hreach e he hlock hwait
  have hinv := Makespan3.BusyProof.inv_of_reachable r hr I hI hreach
  obtain ⟨w, hw, hwrel⟩ := hwait
  -- every machine is still busy at the dispatch time
  have hbusy : ∀ m, e.time ≤ s.ready m := by
    intro m
    have h1 := he.earliest w hw m
    rcases le_max_iff.1 h1 with h2 | h2
    · exact absurd h2 (not_le.2 hwrel)
    · rcases le_max_iff.1 h2 with h3 | h3
      · exact h3
      · exact absurd h3 (not_le.2 hlock)
  have hocc : ∀ m : Machine, ∃ ev, ev ∈ past ∧ ev.machine = m ∧
      ev.time < e.time ∧ e.time ≤ finish I ev := by
    intro m
    rcases hinv.readyWitness m with h0 | ⟨ev, hev, hmach, hfin⟩
    · have := hbusy m
      have := hinv.lockNonneg
      linarith
    · exact ⟨ev, hev, hmach, lt_of_le_of_lt (hinv.pastBeforeLock ev hev) hlock,
        hfin ▸ hbusy m⟩
  choose occ hmem hmach htime hfin using hocc
  refine ⟨occ, ?_, fun m => ⟨hmem m, hmach m, htime m, hfin m⟩⟩
  intro m m' hjob
  have heq : occ m = occ m' :=
    List.inj_on_of_nodup_map hinv.pastNodup (hmem m) (hmem m') hjob
  rw [← hmach m, ← hmach m', heq]

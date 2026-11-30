-- Prove2me | solution 1 for Makespan3.runs_exist
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T21:14:16.213908+00:00
-- url     : https://prove2.me/submissions/3ec83a43-8af8-41de-931a-480157d47822

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Basic

open Makespan3

namespace Makespan3.RunsExistProof

/-- From any state with a pending job, some dispatch is legal: take the least value of
`max (release j) (max (ready m) lockEnd)` over pending jobs `j` and machines `m` as the
dispatch time, a minimizing machine, and a longest released pending job of least index. -/
theorem exists_legal {n : ℕ} (I : Instance n) (s : State n) (hs : s.pending ≠ []) :
    ∃ e : Event n, LegalChoice I s e := by
  classical
  let f : Fin n × Machine → ℝ := fun p => max (I.release p.1) (max (s.ready p.2) s.lockEnd)
  have hne : (s.pending.toFinset ×ˢ (Finset.univ : Finset Machine)).Nonempty := by
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s.pending hs
    exact ⟨(j, 0), Finset.mem_product.2 ⟨List.mem_toFinset.2 hj, Finset.mem_univ _⟩⟩
  obtain ⟨⟨j0, m0⟩, hmem, hmin⟩ := Finset.exists_min_image _ f hne
  have hj0 : j0 ∈ s.pending := List.mem_toFinset.1 (Finset.mem_product.1 hmem).1
  -- the released pending jobs at the dispatch time `f (j0, m0)`
  let Q := s.pending.toFinset.filter (fun j => I.release j ≤ f (j0, m0))
  have hQ : Q.Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj0, le_max_left _ _⟩⟩
  obtain ⟨j1, hj1Q, hj1max⟩ := Finset.exists_max_image Q I.size hQ
  -- the longest ones among them
  let Q' := Q.filter (fun j => I.size j = I.size j1)
  have hQ' : Q'.Nonempty := ⟨j1, Finset.mem_filter.2 ⟨hj1Q, rfl⟩⟩
  have hjsQ' : Q'.min' hQ' ∈ Q' := Finset.min'_mem _ _
  have hjsQ : Q'.min' hQ' ∈ Q := (Finset.mem_filter.1 hjsQ').1
  have hjs_size : I.size (Q'.min' hQ') = I.size j1 := (Finset.mem_filter.1 hjsQ').2
  have hjsP : Q'.min' hQ' ∈ s.pending := List.mem_toFinset.1 (Finset.mem_filter.1 hjsQ).1
  have hjsrel : I.release (Q'.min' hQ') ≤ f (j0, m0) := (Finset.mem_filter.1 hjsQ).2
  refine ⟨⟨Q'.min' hQ', f (j0, m0), m0⟩, ?_⟩
  refine
    { pending := hjsP
      released := hjsrel
      machineReady := ?_
      lockExpired := ?_
      earliest := ?_
      longest := ?_
      tieOrder := ?_ }
  · show s.ready m0 ≤ max (I.release j0) (max (s.ready m0) s.lockEnd)
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · show s.lockEnd ≤ max (I.release j0) (max (s.ready m0) s.lockEnd)
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  · intro j hj m
    exact hmin (j, m) (Finset.mem_product.2 ⟨List.mem_toFinset.2 hj, Finset.mem_univ _⟩)
  · intro j hj hrel
    show I.size j ≤ I.size (Q'.min' hQ')
    rw [hjs_size]
    exact hj1max j (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj, hrel⟩)
  · intro j hj hrel hsz
    show Q'.min' hQ' ≤ j
    apply Finset.min'_le
    exact Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj, hrel⟩, hsz.trans hjs_size⟩

/-- Every state with `k` pending jobs has a complete execution, by induction on `k`:
each legal dispatch removes one pending job. -/
theorem exec_exists {n : ℕ} (r : LockRule) (I : Instance n) :
    ∀ (k : ℕ) (s : State n), s.pending.length = k → ∃ es, Execution r I s es := by
  intro k
  induction k with
  | zero =>
    intro s hs
    exact ⟨[], Execution.done (List.eq_nil_of_length_eq_zero hs)⟩
  | succ k ih =>
    intro s hs
    have hne : s.pending ≠ [] := by
      intro h
      rw [h] at hs
      simp at hs
    obtain ⟨e, he⟩ := exists_legal I s hne
    have hlen : (afterDispatch r I s e).pending.length = k := by
      show (s.pending.erase e.job).length = k
      rw [List.length_erase_of_mem he.pending, hs]
      omega
    obtain ⟨es, hes⟩ := ih _ hlen
    exact ⟨e :: es, Execution.step he hes⟩

end Makespan3.RunsExistProof

theorem solution : Makespan3.RunsExist := by
  unfold Makespan3.RunsExist Makespan3.Total Makespan3.Runs
  intro r n I _
  exact Makespan3.RunsExistProof.exec_exists r I _ (initial n) rfl

-- Prove2me | solution 1 for LogConcaveBarriers.edgeworth_odd_sum_has_odd_term
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:42:38.300126+00:00
-- url     : https://prove2.me/submissions/e3fd1783-5ce3-466e-b367-2a95baa45389

theorem solution :
    ∀ (L : List Nat), (L.sum % 2 = 1) → ∃ x ∈ L, x % 2 = 1 := by
  intro L
  induction L with
  | nil =>
    simp
  | cons a t ih =>
    intro hsum
    simp only [List.sum_cons] at hsum
    by_cases ha : a % 2 = 1
    · exact ⟨a, List.Mem.head t, ha⟩
    · have ht : t.sum % 2 = 1 := by omega
      obtain ⟨x, hx, hodd⟩ := ih ht
      exact ⟨x, List.Mem.tail a hx, hodd⟩

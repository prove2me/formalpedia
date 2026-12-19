-- Prove2me | solution 1 for ChoresWMMS.RatInstance.wmms_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:30:49.986202+00:00
-- url     : https://prove2.me/submissions/1e6edda0-b769-4594-9755-6826c1864bc0

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

open Finset ChoresWMMS ChoresWMMS.RatInstance

theorem solution (I : RatInstance) (i : Fin (I.nPred + 1)) :
    ∃ (A : Fin I.m → Fin (I.nPred + 1)) (j : Fin (I.nPred + 1)),
      (∀ B : Fin I.m → Fin (I.nPred + 1), ∀ k : Fin (I.nPred + 1),
        I.toInstance.cost i (bundle A k) / I.toInstance.w k ≤ unfairness I.toInstance i B) ∧
      WMMS I.toInstance i =
        ((I.w i * (∑ e ∈ bundle A j, I.v i e) / I.w j : ℚ) : ℝ) := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (Fin I.m → Fin (I.nPred + 1))))
    univ_nonempty (fun B => unfairness I.toInstance i B)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Fin (I.nPred + 1))))
    univ_nonempty (fun k => I.toInstance.cost i (bundle A k) / I.toInstance.w k)
  refine ⟨A, j, fun B k => ?_, ?_⟩
  · have h1 : I.toInstance.cost i (bundle A k) / I.toInstance.w k ≤ unfairness I.toInstance i A :=
      Finset.le_sup' (fun k => I.toInstance.cost i (bundle A k) / I.toInstance.w k)
        (Finset.mem_univ k)
    have h2 : unfairness I.toInstance i A ≤ unfairness I.toInstance i B := by
      have := Finset.inf'_le (fun B => unfairness I.toInstance i B) (Finset.mem_univ B)
      rw [← hA]; exact this
    exact le_trans h1 h2
  · unfold WMMS
    rw [hA]
    unfold unfairness
    rw [hj]
    simp only [RatInstance.toInstance, Instance.cost]
    push_cast
    ring

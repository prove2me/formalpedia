-- Prove2me | solution 1 for ChoresWMMS.makespan_lower_bound_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:08:56.101892+00:00
-- url     : https://prove2.me/submissions/b1f8712f-cb91-472e-8eb3-0c4585ccbaa0

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (τ : ℝ)
    (hall : ∀ A : M → N, ∃ j, τ * I.w j ≤ I.cost i (bundle A j)) :
    τ * I.w i ≤ WMMS I i := by
  have hw := hI.1
  have hinf : τ ≤ (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A) := by
    apply Finset.le_inf'
    intro A _
    obtain ⟨j, hj⟩ := hall A
    unfold unfairness
    refine le_trans ?_ (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j))
    rw [le_div_iff₀ (hw j)]
    exact hj
  unfold WMMS
  rw [mul_comm τ]
  exact mul_le_mul_of_nonneg_left hinf (hw i).le

-- Prove2me | solution 1 for MixedPB.mes_satisfies_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:21.724024+00:00
-- url     : https://prove2.me/submissions/dfc46d70-7930-408d-b05a-9e2e910b9930

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Theorems.hex_23.hex_66.Thm_MixedPB_mes_ejr_plus_core

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    EJRPlus I α Pstar := by
  obtain ⟨u, hrun, hterm, rfl⟩ := h
  intro N' hne p hp
  obtain ⟨hpc, hpu⟩ := Finset.mem_sdiff.1 hp
  by_contra hall
  push Not at hall
  have hb0 : ∀ _i : Fin n, 0 ≤ α * I.budget / n := fun _ =>
    div_nonneg (mul_nonneg hα I.budget_pos.le) (Nat.cast_nonneg n)
  have hN' : N' ⊆ supporters I p := by
    intro i hi
    have := (Finset.mem_filter.1 hpc).2 i hi
    simp [supporters, this]
  refine MixedPB.mes_ejr_plus_core I ∅ _ (α * I.budget / n) (fun _ => le_rfl) hb0 u hrun hterm
    p hpu N' hne hN' ?_
  intro i hi
  have h1 := hall i hi
  have hs : voterSatisfaction I I.cost i u.chosen = costSatisfaction I i u.chosen := by
    unfold voterSatisfaction costSatisfaction costSet
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have h0 : voterSatisfaction I I.cost i ∅ = 0 := by simp [voterSatisfaction]
  rw [hs, h0]
  have : (N'.card : ℝ) * (α * I.budget / n) = α * (N'.card : ℝ) * I.budget / n := by ring
  linarith

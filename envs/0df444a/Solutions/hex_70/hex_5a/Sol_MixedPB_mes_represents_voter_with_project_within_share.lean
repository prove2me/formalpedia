-- Prove2me | solution 1 for MixedPB.mes_represents_voter_with_project_within_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:59:26.690601+00:00
-- url     : https://prove2.me/submissions/8aaa7cec-4e7c-4db3-8fdf-a1599a371060

import Theorems.hex_9e.hex_52.Thm_MixedPB_mes_run_cost_equals_spending

set_option autoImplicit false

namespace MixedPB
namespace MESCheapRep

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Voters unrepresented at the end of a run never paid anything, and the chosen set grows. -/
lemma unrep_untouched (I : Instance n P) (μ : P → ℝ) {s u : MESState n P}
    (h : MESRun I μ s u) :
    s.chosen ⊆ u.chosen ∧ ∀ i, I.approvals i ∩ u.chosen = ∅ → u.remaining i = s.remaining i := by
  induction h with
  | refl s => exact ⟨le_rfl, fun _ _ => rfl⟩
  | step s t u p ρ hsel ht _ ih =>
    subst ht
    obtain ⟨hsub, hrem⟩ := ih
    refine ⟨(Finset.subset_insert p s.chosen).trans hsub, fun i hi => ?_⟩
    rw [hrem i hi]
    have hpu : p ∈ u.chosen := hsub (Finset.mem_insert_self p s.chosen)
    have hnot : i ∉ supporters I p := by
      intro hsup
      simp only [supporters, Finset.mem_filter] at hsup
      have : p ∈ I.approvals i ∩ u.chosen := Finset.mem_inter.mpr ⟨hsup.2, hpu⟩
      rw [hi] at this; simp at this
    simp [mesNext, hnot]

end MESCheapRep
end MixedPB

open MixedPB MixedPB.MESCheapRep in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (Q : Finset P)
    (hQ : IsMESOutcome I μ ∅ (fun _ => I.budget / n) Q)
    (i : Fin n) (q : P) (hq : q ∈ I.approvals i) (hc : I.cost q ≤ I.budget / n) :
    (I.approvals i ∩ Q).Nonempty := by
  obtain ⟨u, hrun, hterm, rfl⟩ := hQ
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hb : ∀ j : Fin n, (0 : ℝ) ≤ I.budget / n := fun _ => div_nonneg I.budget_pos.le hn.le
  have hnn := ((mes_run_cost_equals_spending I μ).1 _ u hrun).2 hb
  by_contra hne
  have hi : I.approvals i ∩ u.chosen = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hri : u.remaining i = I.budget / n := (unrep_untouched I μ hrun).2 i hi
  have hqu : q ∉ u.chosen := by
    intro hqu
    have : q ∈ I.approvals i ∩ u.chosen := Finset.mem_inter.mpr ⟨hq, hqu⟩
    rw [hi] at this; simp at this
  have hlt := hterm q hqu
  have hisup : i ∈ supporters I q := by simp [supporters, hq]
  have hge : u.remaining i ≤ SupporterFunds I u q := by
    unfold SupporterFunds
    exact Finset.single_le_sum (fun j _ => hnn j) hisup
  linarith

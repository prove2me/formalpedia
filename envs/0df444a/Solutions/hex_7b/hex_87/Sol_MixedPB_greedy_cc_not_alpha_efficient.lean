-- Prove2me | solution 1 for MixedPB.greedy_cc_not_alpha_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:59:36.498483+00:00
-- url     : https://prove2.me/submissions/4cb0cf6e-4d08-42a8-8438-dd33d6cad746

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace GreedyCCIneffAux

/-- One voter, budget `1`, three approved projects of costs `d/2, d, d`. -/
noncomputable def inst (d : ℝ) (hd : 0 < d) : Instance 1 (Fin 3) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := ![d / 2, d, d]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp <;> linarith
  support_nonempty := fun _ => ⟨0, by simp⟩

variable {d : ℝ} {hd : 0 < d}

lemma supp_all (p : Fin 3) : supporters (inst d hd) p = Finset.univ := by
  ext i; simp [supporters, inst]

lemma welfare_eq (S : Finset (Fin 3)) : welfare (inst d hd) S = costSet (inst d hd) S := by
  unfold welfare costSatisfaction
  rw [Fin.sum_univ_one]
  congr 1
  simp [inst]

/-- Every run from `∅` ends at `{0}`. -/
lemma run_unique (T : Finset (Fin 3)) (h : GreedyCCRun (inst d hd) (inst d hd).budget ∅ T)
    (hd1 : d ≤ 1 / 3) : T = {0} := by
  generalize hS : (∅ : Finset (Fin 3)) = S at h
  cases h with
  | stop _ hstop =>
    exfalso; subst hS
    rcases hstop with hex | hall
    · have := hex 0 (by simp)
      simp [costSet, inst] at this; linarith
    · obtain ⟨x, hx⟩ := hall 0
      simp at hx
  | step _ _ p _ haff hmax hrest =>
    subst hS
    have aff0 : AffordableAt (inst d hd) (inst d hd).budget ∅ 0 :=
      ⟨by simp, by simp [costSet, inst]; linarith⟩
    have hsc := hmax 0 aff0
    have hp0 : p = 0 := by
      by_contra hne
      have hp : p = 1 ∨ p = 2 := by fin_cases p <;> simp_all
      unfold greedyCCScore at hsc
      rw [supp_all, supp_all] at hsc
      have hfilt : (Finset.univ.filter fun i : Fin 1 => (inst d hd).approvals i ∩ ∅ = ∅).card = 1 := by
        simp
      rw [hfilt] at hsc
      have hi := inv_pos.mpr hd
      have e : (2 : ℝ) / d = 2 * d⁻¹ := by ring
      rcases hp with rfl | rfl <;> simp [inst] at hsc <;> linarith
    subst hp0
    have : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
    rw [this] at hrest
    cases hrest with
    | stop _ _ => rfl
    | step _ _ q hunrep _ _ _ =>
      exfalso
      obtain ⟨i, hi⟩ := hunrep
      have : (0 : Fin 3) ∈ (inst d hd).approvals i ∩ {0} := by simp [inst]
      rw [hi] at this; simp at this

end GreedyCCIneffAux

open GreedyCCIneffAux in
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EfficientUpToOne I (α * I.budget) Q := by
  set d := α / 3 with hddef
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1 / 3 := by rw [hddef]; linarith
  refine ⟨1, 3, inst d hd, ⟨{0}, ?_⟩, ?_⟩
  · -- the run `∅ → {0}`
    apply GreedyCCRun.step ∅ {0} 0 ⟨0, by simp⟩
      ⟨by simp, by simp [costSet, inst]; linarith⟩
    · intro q _
      unfold greedyCCScore
      rw [supp_all, supp_all]
      have hi := inv_pos.mpr hd
      have e : (2 : ℝ) / d = 2 * d⁻¹ := by ring
      fin_cases q <;> simp [inst] <;> linarith
    · have : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
      rw [this]
      exact GreedyCCRun.stop _ (Or.inr fun i => ⟨0, by simp [inst]⟩)
  · intro Q hQ heff
    have hQ0 := run_unique Q hQ hd1
    subst hQ0
    have hfeas : FeasibleAt (inst d hd) (α * (inst d hd).budget) {1, 2} := by
      unfold FeasibleAt costSet
      rw [Finset.sum_pair (by decide)]
      simp [inst]; linarith
    have hW : welfare (inst d hd) {1, 2} = 2 * d := by
      rw [welfare_eq]; unfold costSet; rw [Finset.sum_pair (by decide)]; simp [inst]; ring
    rcases heff with hall | ⟨p, hp, hall⟩
    · have := hall _ hfeas
      rw [hW, welfare_eq] at this
      simp [costSet, inst] at this; linarith
    · have := hall _ hfeas
      rw [hW, welfare_eq] at this
      unfold costSet at this
      rw [Finset.sum_insert hp, Finset.sum_singleton] at this
      have hp' : p = 1 ∨ p = 2 := by
        fin_cases p
        · simp at hp
        · simp
        · simp
      rcases hp' with rfl | rfl <;> simp [inst] at this <;> linarith

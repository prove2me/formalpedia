-- Prove2me | solution 1 for MixedPB.greedy_and_seq_phragmen_outcomes_disjoint_welfare_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:10:28.447324+00:00
-- url     : https://prove2.me/submissions/76b62693-5485-4a25-9ea3-92887de4e0ef

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace GreedyVsPhrag

/-- Project 0 (cost 3) approved by all three voters; project 1 (cost 1/10) by voter 0. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![3, 1 / 10]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 3 := rfl
lemma c1 : inst.cost 1 = 1 / 10 := rfl
lemma bud : inst.budget = 3 := rfl

lemma cs0 : costSet inst {0} = 3 := by simp [costSet, c0]
lemma cs1 : costSet inst {1} = 1 / 10 := by simp [costSet, c1]

lemma not_aff_after0 (q : Fin 2) : ¬ AffordableAt inst 3 {0} q := by
  rintro ⟨hq, hc⟩
  fin_cases q
  · simp at hq
  · rw [cs0] at hc; simp [c1] at hc; norm_num at hc

lemma not_aff_after1 (q : Fin 2) : ¬ AffordableAt inst 3 {1} q := by
  rintro ⟨hq, hc⟩
  fin_cases q
  · rw [cs1] at hc; simp [c0] at hc; norm_num at hc
  · simp at hq

lemma not_exh_empty : ¬ ExhaustiveAt inst 3 ∅ := by
  intro h; have := h 1 (by simp); simp [costSet, c1] at this; norm_num at this

lemma aff1_empty : AffordableAt inst 3 ∅ 1 := ⟨by simp, by simp [costSet, c1]; norm_num⟩
lemma aff0_empty : AffordableAt inst 3 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩

lemma exh0 : ExhaustiveAt inst 3 {0} := by
  intro p hp
  fin_cases p
  · simp at hp
  · simp [cs0, c1]

lemma exh1 : ExhaustiveAt inst 3 {1} := by
  intro p hp
  fin_cases p
  · simp [cs1, c0]
  · simp at hp

lemma earned0 (ℓ : Fin 3 → ℝ) (hℓ : ℓ = fun _ => 0) (t : ℝ) :
    phragmenEarned inst ℓ 0 t = 3 * max 0 t := by
  subst hℓ; unfold phragmenEarned; rw [sup0]; simp [Finset.sum_const]

lemma earned1 (ℓ : Fin 3 → ℝ) (hℓ : ℓ = fun _ => 0) (t : ℝ) :
    phragmenEarned inst ℓ 1 t = max 0 t := by
  subst hℓ; unfold phragmenEarned; rw [sup1]; simp

lemma greedy_from0 {T : Finset (Fin 2)} (h : GreedyRun inst 3 .standard {0} T) : T = {0} := by
  cases h with
  | stop => rfl
  | stop_early _ p hv => cases hv
  | step_standard _ _ p _ hmax _ => exact absurd hmax.1 (not_aff_after0 p)
  | step_early _ _ p hv => cases hv

lemma greedy_from_empty {T : Finset (Fin 2)} (h : GreedyRun inst 3 .standard ∅ T) :
    T = {0} := by
  cases h with
  | stop _ hstop => exact absurd hstop not_exh_empty
  | stop_early _ p hv => cases hv
  | step_standard _ _ p _ hmax hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      have := hmax.2 0 aff0_empty
      rw [sup0, sup1] at this; simp at this
    subst hp
    exact greedy_from0 (by simpa using hrest)
  | step_early _ _ p hv => cases hv

lemma phrag_from1 {ℓ ℓf : Fin 3 → ℝ} {T : Finset (Fin 2)}
    (h : SeqPhragmenRun inst 3 ℓ {1} ℓf T) : T = {1} := by
  cases h with
  | stop => rfl
  | step _ _ _ _ p _ haff => exact absurd haff (not_aff_after1 p)

lemma phrag_from_empty {ℓf : Fin 3 → ℝ} {T : Finset (Fin 2)}
    (h : SeqPhragmenRun inst 3 (fun _ => 0) ∅ ℓf T) : T = {1} := by
  cases h with
  | stop _ _ hstop =>
    rcases hstop with hex | hnone
    · exact absurd hex not_exh_empty
    · have := hnone 1 aff1_empty; rw [sup1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    have hp : p = 1 := by
      by_contra hne
      have hp0 : p = 0 := by fin_cases p <;> simp_all
      subst hp0
      rw [earned0 _ rfl, c0] at ht
      have htv : t = 1 := by
        rcases le_total 0 t with h | h
        · rw [max_eq_right h] at ht; linarith
        · rw [max_eq_left h] at ht; linarith
      have := hmin 1 aff1_empty (1 / 10) (by rw [htv]; norm_num)
      rw [earned1 _ rfl, c1] at this
      norm_num at this
    subst hp
    exact phrag_from1 (by simpa using hrest)

lemma greedy_run_exists : GreedyRun inst 3 .standard ∅ {0} := by
  refine GreedyRun.step_standard ∅ {0} 0 rfl ⟨aff0_empty, ?_⟩ ?_
  · intro q _; rw [sup0]; exact Finset.card_le_univ _
  · simpa using (GreedyRun.stop {0} exh0 : GreedyRun inst 3 .standard {0} {0})

lemma phrag_run_exists :
    SeqPhragmenRun inst 3 (fun _ => 0) ∅ (phragmenUpdate inst (fun _ => 0) 1 (1 / 10)) {1} := by
  refine SeqPhragmenRun.step _ ∅ _ {1} 1 (1 / 10) aff1_empty ?_ ?_ ?_
  · rw [earned1 _ rfl, c1]; norm_num
  · intro q _ s hs
    fin_cases q
    · show phragmenEarned inst (fun _ => 0) 0 s < inst.cost 0
      rw [earned0 _ rfl, c0]
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num
    · show phragmenEarned inst (fun _ => 0) 1 s < inst.cost 1
      rw [earned1 _ rfl, c1]
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num
  · simpa using (SeqPhragmenRun.stop _ {1} (Or.inl exh1) :
      SeqPhragmenRun inst 3 (phragmenUpdate inst (fun _ => 0) 1 (1 / 10)) {1}
        (phragmenUpdate inst (fun _ => 0) 1 (1 / 10)) {1})

end GreedyVsPhrag
end MixedPB

open MixedPB MixedPB.GreedyVsPhrag in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      supporters I a = Finset.univ ∧ (supporters I b).card = 1 ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T ↔ T = {a}) ∧
      (∀ T, (∃ ℓf, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T) ↔ T = {b}) := by
  refine ⟨inst, 0, 1, by decide, sup0, by rw [sup1]; rfl, ?_, ?_⟩
  · intro T; rw [bud]
    exact ⟨greedy_from_empty, fun h => h ▸ greedy_run_exists⟩
  · intro T; rw [bud]
    exact ⟨fun ⟨_, h⟩ => phrag_from_empty h, fun h => h ▸ ⟨_, phrag_run_exists⟩⟩

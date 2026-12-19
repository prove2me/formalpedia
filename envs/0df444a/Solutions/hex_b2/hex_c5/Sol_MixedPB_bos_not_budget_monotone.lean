-- Prove2me | solution 1 for MixedPB.bos_not_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:26:16.794337+00:00
-- url     : https://prove2.me/submissions/7d370a24-2642-46f3-9d06-67bd6cac3c7f

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

set_option autoImplicit false

namespace MixedPB
namespace BOSNotMono

/-- Project `y = 0` (cost 3) approved by all three voters; project `x = 1` (cost 6/5)
approved by voter 0. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![3, 6 / 5]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 3 := rfl
lemma c1 : inst.cost 1 = 6 / 5 := rfl

/-- Every `(α, ρ)` making `x` BOS-affordable has `ρ / α ≥ c(x) / b₀`. -/
lemma x_ratio (b : Fin 3 → ℝ) (hb : 0 < b 0) (α ρ : ℝ) (h : BOSAffordable inst b 1 α ρ) :
    (6 / 5) / b 0 ≤ ρ / α := by
  obtain ⟨hα, _, _, he⟩ := h
  rw [sup1, Finset.sum_singleton, c1] at he
  have h1 := min_le_left (b 0) (α * ρ * (6 / 5))
  have h2 := min_le_right (b 0) (α * ρ * (6 / 5))
  have hρ : 1 ≤ ρ := by nlinarith
  rw [div_le_div_iff₀ hb hα]
  nlinarith

lemma y_aff (b : ℝ) (hb : b = 1) : BOSAffordable inst (fun _ => b) 0 1 (1 / 3) := by
  subst hb
  refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
  rw [sup0, c0]; simp [Finset.sum_const]

lemma exh_small : ExhaustiveAt inst (6 / 5) {1} := by
  intro p hp
  fin_cases p
  · simp [costSet, c0, c1]
  · simp at hp

lemma run_small : ∃ bf, BOSRun inst (6 / 5) (fun _ => (6 / 5) / 3) ∅ bf {1} := by
  refine ⟨_, BOSRun.step _ ∅ _ {1} 1 (1 / 3) 1 ⟨by simp, by simp [costSet, c1]⟩ ?_ ?_
    (BOSRun.stop _ {1} (Or.inl exh_small) |> fun h => by simpa using h)⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rw [sup1, Finset.sum_singleton, c1]; norm_num
  · intro q α' ρ' hq hb
    fin_cases q
    · exfalso; have := hq.2; simp [costSet, c0] at this; norm_num at this
    · have := x_ratio _ (by norm_num) α' ρ' hb
      norm_num at this ⊢; linarith

lemma not_aff_after0 (q : Fin 2) : ¬ AffordableAt inst 3 {0} q := by
  rintro ⟨hq, hc⟩
  fin_cases q
  · simp at hq
  · simp [costSet, c0, c1] at hc; norm_num at hc

lemma from0 {b bf : Fin 3 → ℝ} {U : Finset (Fin 2)} (h : BOSRun inst 3 b {0} bf U) : U = {0} := by
  cases h with
  | stop => rfl
  | step _ _ _ _ q _ _ haff => exact absurd haff (not_aff_after0 q)

lemma aff0 : AffordableAt inst 3 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩
lemma aff1 : AffordableAt inst 3 ∅ 1 := ⟨by simp, by simp [costSet, c1]; norm_num⟩

lemma run_large {bf : Fin 3 → ℝ} {U : Finset (Fin 2)}
    (h : BOSRun inst 3 (fun _ => 3 / 3) ∅ bf U) : U = {0} := by
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); simp [costSet, c1] at this; norm_num at this
    · have := hnone 1 aff1 0 (by rw [sup1]; simp); norm_num at this
  | step _ _ _ _ p α ρ haff hbos hmin hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      have h1 := x_ratio _ (by norm_num) α ρ hbos
      have h2 := hmin 0 1 (1 / 3) aff0 (y_aff _ (by norm_num))
      norm_num at h1 h2; linarith
    subst hp
    exact from0 (by simpa using hrest)

end BOSNotMono
end MixedPB

open MixedPB MixedPB.BOSNotMono in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsBOSOutcome I B₁ (fun _ => B₁ / n) ∅ T ∧
      ∀ U, IsBOSOutcome I B₂ (fun _ => B₂ / n) ∅ U → ¬ T ⊆ U := by
  refine ⟨3, inst, 6 / 5, 3, {1}, by norm_num, ?_, ?_⟩
  · unfold IsBOSOutcome; simpa using run_small
  · rintro U ⟨bf, h⟩
    have h' : BOSRun inst 3 (fun _ => 3 / 3) ∅ bf U := by simpa using h
    rw [run_large h']; decide

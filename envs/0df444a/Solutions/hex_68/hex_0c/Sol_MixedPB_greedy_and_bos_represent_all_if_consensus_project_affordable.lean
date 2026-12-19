-- Prove2me | solution 1 for MixedPB.greedy_and_bos_represent_all_if_consensus_project_affordable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:40:27.662006+00:00
-- url     : https://prove2.me/submissions/7abf5ef4-49d7-43f9-b4ac-b6bde9823459

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

set_option autoImplicit false

namespace MixedPB
namespace GreedyBOSConsensus

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)

lemma greedy_mono (I : Instance n P) {B : ℝ} {v : GreedyVariant} {S T : Finset P}
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | stop_early => exact le_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma bos_mono (I : Instance n P) {B : ℝ} {b bf : Fin n → ℝ} {S T : Finset P}
    (h : BOSRun I B b S bf T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | step b S bf T p α ρ _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma full_of_card (I : Instance n P) (p : P) (h : n ≤ (supporters I p).card) :
    supporters I p = Finset.univ := by
  apply Finset.eq_univ_of_card
  have : (supporters I p).card ≤ n := by
    have := Finset.card_le_univ (supporters I p); rwa [Fintype.card_fin] at this
  rw [Fintype.card_fin]; omega

lemma covered (I : Instance n P) (p : P) (hp : supporters I p = Finset.univ) (T : Finset P)
    (hT : p ∈ T) (i : Fin n) : (I.approvals i ∩ T).Nonempty := by
  have hi : i ∈ supporters I p := by rw [hp]; simp
  simp only [supporters, Finset.mem_filter] at hi
  exact ⟨p, Finset.mem_inter.mpr ⟨hi.2, hT⟩⟩

/-- Every BOS ratio of `q` is at least `1 / |N_q|`. -/
lemma bos_ratio_ge (I : Instance n P) (b : Fin n → ℝ) (q : P) (α ρ : ℝ)
    (h : BOSAffordable I b q α ρ) : 1 / ((supporters I q).card : ℝ) ≤ ρ / α := by
  obtain ⟨hα, hα1, hρ, he⟩ := h
  have hN := card_pos I q
  have hc := I.cost_pos q
  have hle : α * I.cost q ≤ (supporters I q).card * (α * ρ * I.cost q) := by
    rw [he]
    calc ∑ i ∈ supporters I q, min (b i) (α * ρ * I.cost q)
        ≤ ∑ _i ∈ supporters I q, α * ρ * I.cost q := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = _ := by simp [Finset.sum_const]
  have h1 : 1 ≤ (supporters I q).card * ρ := by
    have : α * I.cost q * 1 ≤ α * I.cost q * ((supporters I q).card * ρ) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [div_le_div_iff₀ hN hα]
  nlinarith

end GreedyBOSConsensus
end MixedPB

open MixedPB MixedPB.GreedyBOSConsensus in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget) :
    (∀ T, GreedyRun I I.budget .standard ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
    (∀ bf T, BOSRun I I.budget (fun _ => I.budget / n) ∅ bf T →
      ∀ i, (I.approvals i ∩ T).Nonempty) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hcardy : (supporters I y).card = n := by rw [hy]; simp
  have haffy : AffordableAt I I.budget ∅ y := ⟨by simp, by simpa [costSet] using hcost⟩
  constructor
  · intro T h
    cases h with
    | stop _ hstop => exact absurd haffy.2 (not_le.mpr (hstop y (by simp)))
    | stop_early _ _ hv => cases hv
    | step_standard _ _ p _ hmax hrest =>
      have hp := hmax.2 y haffy
      rw [hcardy] at hp
      exact covered I p (full_of_card I p hp) T (greedy_mono I hrest (by simp))
    | step_early _ _ _ hv => cases hv
  · intro bf T h
    have hb : 0 < I.budget / n := div_pos I.budget_pos hn
    cases h with
    | stop _ _ hstop =>
      exfalso
      rcases hstop with hex | hnone
      · exact absurd haffy.2 (not_le.mpr (hex y (by simp)))
      · have := hnone y haffy ⟨0, I.n_pos⟩ (by rw [hy]; simp)
        linarith
    | step _ _ _ _ p α ρ _ hbos hmin hrest =>
      -- `y` is `(1, 1/n)`-affordable
      have hyaff : BOSAffordable I (fun _ => I.budget / n) y 1 (1 / n) := by
        refine ⟨by norm_num, le_rfl, by positivity, ?_⟩
        simp only [Finset.sum_const, nsmul_eq_mul, hcardy]
        have : 1 * (1 / (n : ℝ)) * I.cost y ≤ I.budget / n := by
          rw [one_mul, div_mul_eq_mul_div, one_mul]
          exact div_le_div_of_nonneg_right hcost hn.le
        rw [min_eq_right this]; field_simp
      have h1 := hmin y 1 (1 / n) haffy hyaff
      have h2 := bos_ratio_ge I _ p α ρ hbos
      have hNp := card_pos I p
      have h3 : 1 / ((supporters I p).card : ℝ) ≤ 1 / n := by
        have := le_trans h2 h1; simpa using this
      rw [one_div_le_one_div hNp hn] at h3
      have hfull := full_of_card I p (by exact_mod_cast h3)
      exact covered I p hfull T (bos_mono I hrest (by simp))

-- Prove2me | solution 1 for MixedPB.exists_seq_phragmen_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:06:36.18548+00:00
-- url     : https://prove2.me/submissions/bc3921d5-3266-4a3c-8a8b-6cdc5129306b

import Theorems.hex_57.hex_0c.Thm_MixedPB_seq_phragmen_adapted_time_exists_unique
import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
set_option autoImplicit false
open MixedPB

namespace PhragExistAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma earned_mono (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) {s t : ℝ} (h : s ≤ t) :
    phragmenEarned I ℓ q s ≤ phragmenEarned I ℓ q t :=
  Finset.sum_le_sum fun i _ => max_le_max le_rfl (by linarith)

noncomputable def tau (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) : ℝ :=
  Classical.choose (seq_phragmen_adapted_time_exists_unique I ℓ q).exists

lemma tau_spec (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) :
    phragmenEarned I ℓ q (tau I ℓ q) = I.cost q :=
  Classical.choose_spec (seq_phragmen_adapted_time_exists_unique I ℓ q).exists

lemma earned_lt (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) {s : ℝ} (hs : s < tau I ℓ q) :
    phragmenEarned I ℓ q s < I.cost q := by
  have hle : phragmenEarned I ℓ q s ≤ I.cost q := by
    rw [← tau_spec I ℓ q]; exact earned_mono I ℓ q hs.le
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hu := (seq_phragmen_adapted_time_exists_unique I ℓ q).unique h (tau_spec I ℓ q)
    linarith

lemma exists_run (I : Instance n P) (B : ℝ) :
    ∀ (k : ℕ) (ℓ : Fin n → ℝ) (S : Finset P), (Finset.univ \ S).card = k →
      ∃ ℓf T, SeqPhragmenRun I B ℓ S ℓf T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ℓ S hk
    by_cases hex : ExhaustiveAt I B S
    · exact ⟨ℓ, S, SeqPhragmenRun.stop ℓ S (Or.inl hex)⟩
    · classical
      have hne : (Finset.univ.filter fun q => AffordableAt I B S q).Nonempty := by
        unfold ExhaustiveAt at hex
        simp only [not_forall, not_lt] at hex
        obtain ⟨q, hq, hle⟩ := hex
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hle⟩⟩
      obtain ⟨p, hpA, hpmin⟩ := Finset.exists_min_image _ (tau I ℓ) hne
      have haff : AffordableAt I B S p := (Finset.mem_filter.mp hpA).2
      have hlt : (Finset.univ \ insert p S).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert p S), fun hsub => ?_⟩
        have hp : p ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haff.1⟩
        have := hsub hp
        simp at this
      obtain ⟨ℓf, T, hrun⟩ := ih _ hlt (phragmenUpdate I ℓ p (tau I ℓ p)) (insert p S) rfl
      refine ⟨ℓf, T, SeqPhragmenRun.step ℓ S ℓf T p (tau I ℓ p) haff (tau_spec I ℓ p) ?_ hrun⟩
      intro q hq s hs
      exact earned_lt I ℓ q (lt_of_lt_of_le hs
        (hpmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)))

end PhragExistAux

open PhragExistAux in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (π : Fin n → ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsSeqPhragmenOutcome I B π P₀ Pstar ∧ P₀ ⊆ Pstar ∧ ExhaustiveAt I B Pstar ∧
      (costSet I P₀ ≤ B → costSet I Pstar ≤ B) := by
  obtain ⟨ℓf, T, h⟩ := exists_run I B _ π P₀ rfl
  obtain ⟨hsub, hfeas, hex, -, -⟩ := seq_phragmen_run_properties I B π ℓf P₀ T h
  exact ⟨T, ⟨ℓf, h⟩, hsub, hex, hfeas⟩

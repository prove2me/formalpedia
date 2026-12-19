-- Prove2me | solution 1 for MixedPB.seq_phragmen_fails_alpha_ejr_plus_above_one_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:24:33.742517+00:00
-- url     : https://prove2.me/submissions/2a3c9a60-7c95-498c-82c3-0389feee0445

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace PhragHalf

noncomputable def inst (k : ℕ) (hk : 1 ≤ k) : Instance k (Fin (k + 1)) where
  budget := 4 * (k : ℝ) ^ 2 - k - 1
  approvals := fun i => {Fin.castSucc i, Fin.last k}
  cost := fun p => if p = Fin.last k then 2 * (k : ℝ) ^ 2 else 2 * k - 1
  n_pos := hk
  budget_pos := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                   nlinarith
  cost_pos := fun p => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    split_ifs <;> nlinarith
  support_nonempty := fun p => by
    rcases Fin.eq_castSucc_or_eq_last p with ⟨j, rfl⟩ | rfl
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

variable {k : ℕ} {hk : 1 ≤ k}

lemma hB : (inst k hk).budget = 4 * (k : ℝ) ^ 2 - k - 1 := rfl

lemma cost_small (j : Fin k) : (inst k hk).cost (Fin.castSucc j) = 2 * k - 1 := by
  simp only [inst, if_neg (Fin.castSucc_ne_last j)]

lemma cost_last : (inst k hk).cost (Fin.last k) = 2 * (k : ℝ) ^ 2 := by
  simp [inst]

lemma supp_small (j : Fin k) : supporters (inst k hk) (Fin.castSucc j) = {j} := by
  ext i
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    inst, Finset.mem_insert, Fin.castSucc_inj, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd h (Fin.castSucc_ne_last j)
  · intro h; left; exact h.symm

lemma supp_last : supporters (inst k hk) (Fin.last k) = Finset.univ := by
  ext i; simp [supporters, inst]

/-- The small projects. -/
def smalls (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)

lemma cost_of_no_last (S : Finset (Fin (k + 1))) (hS : Fin.last k ∉ S) :
    costSet (inst k hk) S = S.card * (2 * k - 1) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => (2 * (k : ℝ) - 1)), Finset.sum_const, nsmul_eq_mul]
  intro p hp
  rcases Fin.eq_castSucc_or_eq_last p with ⟨j, rfl⟩ | rfl
  · exact cost_small j
  · exact absurd hp hS

lemma card_le (hk : 1 ≤ k) (S : Finset (Fin (k + 1))) (hS : Fin.last k ∉ S) (j : Fin k)
    (hj : Fin.castSucc j ∉ S) : (S.card : ℝ) ≤ k - 1 := by
  have hsub : S ⊆ (Finset.univ.erase (Fin.last k)).erase (Fin.castSucc j) := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hp), Finset.mem_erase.mpr ⟨fun h => hS (h ▸ hp), Finset.mem_univ _⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  have : S.card ≤ k - 1 := by omega
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [← h1]; exact_mod_cast this

lemma small_affordable (S : Finset (Fin (k + 1))) (hS : Fin.last k ∉ S) (j : Fin k)
    (hj : Fin.castSucc j ∉ S) :
    AffordableAt (inst k hk) (inst k hk).budget S (Fin.castSucc j) := by
  refine ⟨hj, ?_⟩
  rw [cost_of_no_last S hS, cost_small, hB]
  have hc := card_le hk S hS j hj
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 2 * k - 1)]

lemma eq_smalls (S : Finset (Fin (k + 1))) (hS : Fin.last k ∉ S)
    (hall : ∀ j : Fin k, Fin.castSucc j ∈ S) : S = smalls k := by
  ext p
  rcases Fin.eq_castSucc_or_eq_last p with ⟨j, rfl⟩ | rfl
  · simp only [smalls, Finset.mem_erase, ne_eq, Fin.castSucc_ne_last j, not_false_eq_true,
      Finset.mem_univ, and_self, iff_true]
    exact hall j
  · simp [smalls, hS]

lemma card_smalls : ((smalls k).card : ℝ) = k := by
  simp [smalls, Finset.card_erase_of_mem]

lemma run_inv (ℓ : Fin k → ℝ) (S : Finset (Fin (k + 1))) (ℓf : Fin k → ℝ) (T : Finset (Fin (k + 1)))
    (h : SeqPhragmenRun (inst k hk) (inst k hk).budget ℓ S ℓf T) :
    Fin.last k ∉ S → (∀ i, 0 ≤ ℓ i) → (∀ i, Fin.castSucc i ∉ S → ℓ i = 0) → T = smalls k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  induction h with
  | stop ℓ S hstop =>
    intro hS _ _
    refine eq_smalls S hS fun j => ?_
    by_contra hj
    have haff := small_affordable (hk := hk) S hS j hj
    rcases hstop with hex | hnone
    · exact absurd haff.2 (not_le.mpr (hex _ hj))
    · have := hnone _ haff; rw [supp_small] at this; simp at this
  | step ℓ S ℓf T p t haff ht hmin hrest ih =>
    intro hS hℓ h0
    rcases Fin.eq_castSucc_or_eq_last p with ⟨j, rfl⟩ | rfl
    · -- buying the small project of voter j
      have hj0 : ℓ j = 0 := h0 j haff.1
      have ht' : t = 2 * k - 1 := by
        unfold phragmenEarned at ht
        rw [supp_small, Finset.sum_singleton, hj0, cost_small] at ht
        rcases le_total 0 (t - 0) with h1 | h1
        · rw [max_eq_right h1] at ht; linarith
        · rw [max_eq_left h1] at ht; linarith
      refine ih ?_ ?_ ?_
      · intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Fin.castSucc_ne_last j h.symm
        · exact hS h
      · intro i
        unfold phragmenUpdate
        split_ifs
        · exact le_trans (hℓ i) (le_max_left _ _)
        · exact hℓ i
      · intro i hi
        have hiS : Fin.castSucc i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        unfold phragmenUpdate
        rw [supp_small, if_neg (by simpa using hij)]
        exact h0 i hiS
    · exfalso
      by_cases hall : ∀ j : Fin k, Fin.castSucc j ∈ S
      · have hSe := eq_smalls S hS hall
        have := haff.2
        rw [hSe, cost_of_no_last _ (by simp [smalls]), card_smalls, cost_last, hB] at this
        nlinarith
      · simp only [not_forall] at hall
        obtain ⟨j, hj⟩ := hall
        have hajf := small_affordable (hk := hk) S hS j hj
        -- the common project needs time at least 2k
        have ht2 : 2 * (k : ℝ) ≤ t := by
          unfold phragmenEarned at ht
          rw [supp_last, cost_last] at ht
          have hle : ∑ i : Fin k, max 0 (t - ℓ i) ≤ ∑ _i : Fin k, max 0 t :=
            Finset.sum_le_sum fun i _ => max_le_max le_rfl (by linarith [hℓ i])
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
          by_contra hlt
          rw [not_le] at hlt
          rcases le_total 0 t with h1 | h1
          · rw [max_eq_right h1] at hle; nlinarith
          · rw [max_eq_left h1] at hle; nlinarith
        have := hmin _ hajf (2 * k - 1) (by linarith)
        unfold phragmenEarned at this
        rw [supp_small, Finset.sum_singleton, h0 j hj, cost_small] at this
        rw [max_eq_right (by linarith)] at this
        linarith

end PhragHalf

open PhragHalf in
theorem solution (α : ℝ) (hα : 1 / 2 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I α Q := by
  obtain ⟨k, hk2⟩ := exists_nat_ge (2 / (2 * α - 1))
  set K := max k 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKk : (k : ℝ) ≤ K := by exact_mod_cast le_max_left k 1
  have hpos : 0 < 2 * α - 1 := by linarith
  have hKα : 2 ≤ (K : ℝ) * (2 * α - 1) := by
    have := (div_le_iff₀ hpos).mp hk2
    nlinarith
  refine ⟨K, K + 1, inst K hK, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome (inst K hK) (inst K hK).budget (fun _ => 0) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨ℓf, h⟩ hejr
    have hQ := run_inv (hk := hK) _ _ _ _ h (by simp) (fun _ => le_rfl) (fun _ _ => rfl)
    subst hQ
    have hmem : Fin.last K ∈ commonApproved (inst K hK) Finset.univ \ smalls K := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => by simp [inst]⟩, by simp [smalls]⟩
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := hejr Finset.univ hne _ hmem
    have hsat : costSatisfaction (inst K hK) i (smalls K) = 2 * K - 1 := by
      unfold costSatisfaction
      have : smalls K ∩ (inst K hK).approvals i = {Fin.castSucc i} := by
        ext p
        simp only [smalls, inst, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact h
          · exact absurd h hne
        · intro h; exact ⟨h ▸ Fin.castSucc_ne_last i, Or.inl h⟩
      rw [this]; unfold costSet; rw [Finset.sum_singleton, cost_small]
    rw [hsat, cost_last, hB, Finset.card_univ, Fintype.card_fin] at hi
    have hKpos : (0 : ℝ) < K := by linarith
    have hBpos : (0 : ℝ) < 4 * (K : ℝ) ^ 2 - K - 1 := by nlinarith
    have hsimp : α * K * (4 * (K : ℝ) ^ 2 - K - 1) / K = α * (4 * (K : ℝ) ^ 2 - K - 1) := by
      field_simp
    rw [hsimp] at hi
    have h1 : ((K : ℝ) + 2) * (4 * (K : ℝ) ^ 2 - K - 1) ≤ 2 * K * α * (4 * (K : ℝ) ^ 2 - K - 1) := by
      apply mul_le_mul_of_nonneg_right _ hBpos.le
      nlinarith
    have h2 : 2 * (K : ℝ) * (2 * K ^ 2 + 2 * K - 1) ≤ ((K : ℝ) + 2) * (4 * K ^ 2 - K - 1) := by
      nlinarith
    have h3 : 2 * (K : ℝ) * (2 * K ^ 2 + 2 * K - 1) ≤ 2 * K * (α * (4 * (K : ℝ) ^ 2 - K - 1)) := by
      nlinarith
    have h4 : 2 * (K : ℝ) ^ 2 + 2 * K - 1 ≤ α * (4 * (K : ℝ) ^ 2 - K - 1) :=
      le_of_mul_le_mul_left h3 (by positivity)
    linarith

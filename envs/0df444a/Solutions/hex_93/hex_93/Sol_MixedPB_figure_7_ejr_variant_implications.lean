-- Prove2me | solution 1 for MixedPB.figure_7_ejr_variant_implications
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:39.024845+00:00
-- url     : https://prove2.me/submissions/7182e5ad-ef04-4335-953c-dd1b2cae7271

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB.EJRChainLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma subset_approvals (I : Instance n P) {α : ℝ} {N' : Finset (Fin n)} {T : Finset P}
    (h : IsCohesive I α N' T) {i : Fin n} (hi : i ∈ N') : T ⊆ I.approvals i := by
  intro p hp
  have := h.2.1 hp
  simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this i hi

lemma subset_of_diff_empty (I : Instance n P) {i : Fin n} {T Pstar : Finset P}
    (hT : T ⊆ I.approvals i) (h : I.approvals i \ Pstar = ∅) : T ⊆ Pstar := by
  intro p hp
  by_contra hn
  have : p ∈ I.approvals i \ Pstar := Finset.mem_sdiff.2 ⟨hT hp, hn⟩
  rw [h] at this; simp at this

lemma costSet_nonneg (I : Instance n P) (S : Finset P) : 0 ≤ costSet I S :=
  Finset.sum_nonneg fun p _ => (I.cost_pos p).le

lemma costSet_singleton (I : Instance n P) (p : P) : costSet I {p} = I.cost p := by
  simp [costSet]

omit [Fintype P] in
lemma card_first (T Pstar : Finset P) (k : ℕ) (hk : 1 ≤ k) (h : T ⊆ Pstar) :
    (T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ) := by
  rw [Finset.inter_eq_left.2 h]; omega

end MixedPB.EJRChainLemma

open MixedPB MixedPB.EJRChainLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) :
    (EJR1 I α Pstar ↔ EJRk I α 1 Pstar) ∧
    (∀ k : ℕ, EJRk I α k Pstar → EJRk I α (k + 1) Pstar) ∧
    (∀ k : ℕ, 1 ≤ k → EJR I α Pstar → EJRk I α k Pstar) ∧
    (∀ α' : ℝ, α' ≤ α →
      (EJR I α Pstar → EJR I α' Pstar) ∧ (EJR1 I α Pstar → EJR1 I α' Pstar) ∧
      ∀ k : ℕ, EJRk I α k Pstar → EJRk I α' k Pstar) := by
  refine ⟨⟨fun h N' T hc => ?_, fun h N' T hc => ?_⟩, fun k h N' T hc => ?_,
    fun k hk h N' T hc => ?_, fun α' hα => ?_⟩
  · -- EJR1 → EJR-1
    rcases h N' T hc with hT | ⟨i, hi, p, hp, hlt⟩
    · exact Or.inl (card_first T Pstar 1 le_rfl hT)
    · refine Or.inr ⟨i, hi, {p}, Finset.singleton_subset_iff.2 hp, by simp, ?_⟩
      rwa [costSet_singleton]
  · -- EJR-1 → EJR1
    rcases h N' T hc with hcard | ⟨i, hi, Q, hQ, hQc, hlt⟩
    · left
      have hle : T.card ≤ (T ∩ Pstar).card := by omega
      have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
      rw [← this]; exact Finset.inter_subset_right
    · have hTA := subset_approvals I hc hi
      rcases (I.approvals i \ Pstar).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
      · exact Or.inl (subset_of_diff_empty I hTA he)
      · right
        rcases Q.eq_empty_or_nonempty with hQe | ⟨p, hp⟩
        · refine ⟨i, hi, p0, hp0, ?_⟩
          have h0 : costSet I (∅ : Finset P) = 0 := by simp [costSet]
          rw [hQe, h0] at hlt
          linarith [I.cost_pos p0]
        · refine ⟨i, hi, p, hQ hp, ?_⟩
          have hsub : Q ⊆ {p} := fun q hq =>
            Finset.mem_singleton.2 (Finset.card_le_one.1 hQc q hq p hp)
          have : costSet I Q ≤ costSet I {p} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (I.cost_pos x).le
          rw [costSet_singleton] at this
          linarith
  · -- EJR-k → EJR-(k+1)
    rcases h N' T hc with hcard | ⟨i, hi, Q, hQ, hQc, hlt⟩
    · left; push_cast; linarith
    · exact Or.inr ⟨i, hi, Q, hQ, by omega, hlt⟩
  · -- EJR → EJR-k
    rcases h N' T hc with hT | ⟨i, hi, hle⟩
    · exact Or.inl (card_first T Pstar k hk hT)
    · have hTA := subset_approvals I hc hi
      rcases (I.approvals i \ Pstar).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
      · exact Or.inl (card_first T Pstar k hk (subset_of_diff_empty I hTA he))
      · refine Or.inr ⟨i, hi, {p0}, Finset.singleton_subset_iff.2 hp0, by simpa using hk, ?_⟩
        rw [costSet_singleton]; linarith [I.cost_pos p0]
  · -- budget-share monotonicity
    have hcoh : ∀ N' T, IsCohesive I α' N' T → IsCohesive I α N' T := by
      rintro N' T ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3.trans ?_⟩
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply mul_le_mul_of_nonneg_right _ I.budget_pos.le
      exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
    exact ⟨fun h N' T hc => h N' T (hcoh N' T hc), fun h N' T hc => h N' T (hcoh N' T hc),
      fun k h N' T hc => h N' T (hcoh N' T hc)⟩

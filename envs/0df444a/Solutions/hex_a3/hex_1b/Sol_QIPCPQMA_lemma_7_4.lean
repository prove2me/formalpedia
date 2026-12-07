-- Prove2me | solution 1 for QIPCPQMA.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:46.111486+00:00
-- url     : https://prove2.me/submissions/33804975-75ac-41c9-8a79-a2367ba2175d

import Definitions.hex_21.hex_e6.Def_QIPCPQMA_PCPP

namespace Sol
open QIPCPQMA
open Classical

lemma acc_nonneg {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr) (u : Inst)
    (y : F2Vec ly) (π : F2Vec lw) : 0 ≤ T.accProb u y π := by
  unfold PCPPVerifier.accProb; positivity

lemma acc_le_one {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr) (u : Inst)
    (y : F2Vec ly) (π : F2Vec lw) : T.accProb u y π ≤ 1 := by
  unfold PCPPVerifier.accProb
  rw [div_le_one (by positivity)]
  have h := Finset.card_le_univ (Finset.univ.filter fun ρ : Fin lr → Bool => T.decide u y π ρ = true)
  have h2 : Fintype.card (Fin lr → Bool) = 2 ^ lr := by simp
  rw [h2] at h
  exact_mod_cast h

lemma far_lt {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr)
    (L : Inst → F2Vec ly → Prop) (δ s : ℝ) (hT : IsPCPP T L δ s) (g : Inst → F2Vec ly → Prop)
    (hcond : ∀ u e, (∃ z, L u z ∧ relDist e z ≤ δ) → g u e) (u : Inst) (e : F2Vec ly)
    (hg : ¬ g u e) (π : F2Vec lw) : T.accProb u e π < s := by
  apply hT.2.2.2.2.2 u e
  intro z hz
  by_contra hle
  exact hg (hcond u e ⟨z, hz, not_lt.1 hle⟩)

theorem l74 {O : Type*} [Fintype O] {lx ly lw lr k : ℕ} (TP : F2Vec ly → Prop)
    (DP : F2Vec ly → F2Vec k) (f : F2Vec k → F2Vec lx)
    (T : PCPPVerifier (F2Vec lx) ly lw lr) (δ s : ℝ)
    (hT : IsPCPP T (fun u e => f (DP e) = u ∧ TP e) δ s)
    (hcond : ∀ u e, (∃ z, (f (DP z) = u ∧ TP z) ∧ relDist e z ≤ δ) → f (DP e) = u)
    (α : O × F2Vec lx × F2Vec ly × F2Vec lw → ℂ) (hα : nsq α = 1) :
    pcppAccept T α ≤
        ∑ q, ‖α q‖ ^ 2 * max s (if f (DP q.2.2.1) = q.2.1 then 1 else 0) ∧
      -s + ∑ q, ‖α q‖ ^ 2 * (if f (DP q.2.2.1) ≠ q.2.1 then 1 else 0) ≤ pcppReject T α := by
  have hs : 0 ≤ s := hT.2.2.1
  have hfar := far_lt T _ δ s hT (fun u e => f (DP e) = u) hcond
  constructor
  · unfold pcppAccept
    apply Finset.sum_le_sum; intro q _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hg : f (DP q.2.2.1) = q.2.1
    · rw [if_pos hg]; exact (acc_le_one _ _ _ _).trans (le_max_right _ _)
    · exact (hfar _ _ hg _).le.trans (le_max_left _ _)
  · unfold pcppReject
    have key : ∑ q, ‖α q‖ ^ 2 * (if f (DP q.2.2.1) ≠ q.2.1 then (1:ℝ) else 0) ≤
        ∑ q, (‖α q‖ ^ 2 * (1 - T.accProb q.2.1 q.2.2.1 q.2.2.2) + s * ‖α q‖ ^ 2) := by
      apply Finset.sum_le_sum; intro q _
      have hn : 0 ≤ ‖α q‖ ^ 2 := by positivity
      by_cases hg : f (DP q.2.2.1) = q.2.1
      · rw [if_neg (not_not.2 hg)]
        have := acc_le_one T q.2.1 q.2.2.1 q.2.2.2
        nlinarith
      · rw [if_pos hg]
        have := hfar _ _ hg q.2.2.2
        nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
    unfold nsq at hα
    rw [hα] at key
    linarith

end Sol

open Classical QIPCPQMA in
theorem solution {O : Type*} [Fintype O] {lx ly lw lr k : ℕ} (TP : F2Vec ly → Prop)
    (DP : F2Vec ly → F2Vec k) (f : F2Vec k → F2Vec lx)
    (T : PCPPVerifier (F2Vec lx) ly lw lr) (δ s : ℝ)
    (hT : IsPCPP T (fun u e => f (DP e) = u ∧ TP e) δ s)
    (hcond : ∀ u e, (∃ z, (f (DP z) = u ∧ TP z) ∧ relDist e z ≤ δ) → f (DP e) = u)
    (α : O × F2Vec lx × F2Vec ly × F2Vec lw → ℂ) (hα : nsq α = 1) :
    pcppAccept T α ≤
        ∑ q, ‖α q‖ ^ 2 * max s (if f (DP q.2.2.1) = q.2.1 then 1 else 0) ∧
      -s + ∑ q, ‖α q‖ ^ 2 * (if f (DP q.2.2.1) ≠ q.2.1 then 1 else 0) ≤ pcppReject T α :=
  Sol.l74 TP DP f T δ s hT hcond α hα

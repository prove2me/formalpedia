-- Prove2me | solution 1 for MixedPB.value_greedy_alpha_efficiency_general_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:21.006407+00:00
-- url     : https://prove2.me/submissions/ddbe8e76-5bd1-4941-bfac-622840fc3255

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule

set_option autoImplicit false

namespace MixedPB

namespace VGEff

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- μ-welfare. -/
abbrev W (I : Instance n P) (μ : P → ℝ) (S : Finset P) : ℝ := ∑ i, voterSatisfaction I μ i S

noncomputable abbrev v (I : Instance n P) (μ : P → ℝ) (p : P) : ℝ := projectValue I μ p

theorem welfare_eq (I : Instance n P) (μ : P → ℝ) (S : Finset P) :
    W I μ S = ∑ p ∈ S, I.cost p * v I μ p := by
  unfold W voterSatisfaction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hf : (∑ i, if p ∈ I.approvals i then μ p else 0) = (supporters I p).card * μ p := by
    rw [← Finset.sum_filter]
    simp [supporters]
  rw [hf]
  unfold v projectValue
  have := (I.cost_pos p).ne'
  field_simp

theorem v_nonneg (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (p : P) : 0 ≤ v I μ p := by
  unfold v projectValue
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hμ p)) (I.cost_pos p).le

theorem welfare_mono (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) {S T : Finset P}
    (h : S ⊆ T) : W I μ S ≤ W I μ T := by
  rw [welfare_eq, welfare_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ =>
    mul_nonneg (I.cost_pos p).le (v_nonneg I μ hμ p)

theorem costSet_union_le (I : Instance n P) (S T : Finset P) :
    costSet I (S ∪ T) ≤ costSet I S + costSet I T := by
  unfold costSet
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := I.cost)
  have : 0 ≤ ∑ p ∈ S ∩ T, I.cost p := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  linarith

theorem costSet_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => (I.cost_pos p).le

theorem run_subset (I : Instance n P) (μ : P → ℝ) (B : ℝ) {S T : Finset P}
    (h : ValueGreedyRun I μ B S T) : S ⊆ T := by
  induction h with
  | stop => exact subset_rfl
  | step S T p _ _ _ ih => exact (Finset.subset_insert _ _).trans ih

theorem exists_argmax (I : Instance n P) (μ : P → ℝ) (S : Finset P) (hS : S ≠ Finset.univ) :
    ∃ m, m ∉ S ∧ ∀ u, u ∉ S → v I μ u ≤ v I μ m := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro h
    exact hS (Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ \ S) (v I μ) hne
  exact ⟨m, (Finset.mem_sdiff.1 hm).2, fun u hu => hmax u (by simp [hu])⟩

theorem key (I : Instance n P) (μ : P → ℝ) (B : ℝ) (P₀ : Finset P) {S T : Finset P}
    (h : ValueGreedyRun I μ B S T) :
    P₀ ⊆ S → (∀ g ∈ S, g ∉ P₀ → ∀ u, u ∉ S → v I μ u ≤ v I μ g) →
    T = Finset.univ ∨ ∃ S' p', S' ⊆ T ∧ P₀ ⊆ S' ∧ p' ∉ S' ∧
      B < costSet I S' + I.cost p' ∧
      (∀ g ∈ S', g ∉ P₀ → v I μ p' ≤ v I μ g) ∧ (∀ u, u ∉ S' → v I μ u ≤ v I μ p') := by
  induction h with
  | stop S hstop =>
    intro hP0 hinv
    by_cases hS : S = Finset.univ
    · exact Or.inl hS
    · obtain ⟨m, hm, hmax⟩ := exists_argmax I μ S hS
      exact Or.inr ⟨S, m, subset_rfl, hP0, hm, hstop m hm,
        fun g hg hgP => hinv g hg hgP m hm, hmax⟩
  | step S T p haffp hmax hrest ih =>
    intro hP0 hinv
    have hS : S ≠ Finset.univ := fun h => haffp.1 (h ▸ Finset.mem_univ p)
    obtain ⟨m, hm, hmmax⟩ := exists_argmax I μ S hS
    by_cases haff : costSet I S + I.cost m ≤ B
    · have hmp : v I μ m ≤ v I μ p := hmax m ⟨hm, haff⟩
      apply ih (hP0.trans (Finset.subset_insert _ _))
      intro g hg hgP u hu
      have hu' : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 hg with rfl | hg'
      · exact (hmmax u hu').trans hmp
      · exact hinv g hg' hgP u hu'
    · rw [not_le] at haff
      exact Or.inr ⟨S, m, (Finset.subset_insert _ _).trans (run_subset I μ B hrest), hP0, hm,
        haff, fun g hg hgP => hinv g hg hgP m hm, hmmax⟩

theorem exchange (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (P₀ S' : Finset P)
    (p' : P) (Wb : ℝ)
    (hP0 : P₀ ⊆ S') (hp' : p' ∉ S')
    (hW : Wb < costSet I S' + I.cost p' - costSet I P₀)
    (hge : ∀ g ∈ S', g ∉ P₀ → v I μ p' ≤ v I μ g)
    (hle : ∀ u, u ∉ S' → v I μ u ≤ v I μ p')
    (Q : Finset P) (hQ : costSet I Q ≤ Wb) :
    W I μ Q ≤ W I μ (insert p' S') := by
  set G := insert p' S' with hG
  set s : ℝ := v I μ p'
  have hs : 0 ≤ s := v_nonneg I μ hμ p'
  rw [welfare_eq, welfare_eq]
  have hQsplit := Finset.sum_inter_add_sum_sdiff Q G (fun p => I.cost p * v I μ p)
  have hGsplit := Finset.sum_inter_add_sum_sdiff G Q (fun p => I.cost p * v I μ p)
  rw [Finset.inter_comm] at hGsplit
  have hout : ∑ p ∈ Q \ G, I.cost p * v I μ p ≤ s * costSet I (Q \ G) := by
    unfold costSet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' : u ∉ S' := fun h => (Finset.mem_sdiff.1 hu).2 (Finset.mem_insert_of_mem h)
    have : v I μ u ≤ s := hle u hu'
    nlinarith [I.cost_pos u]
  have hin : s * costSet I ((G \ Q) \ P₀) ≤ ∑ p ∈ G \ Q, I.cost p * v I μ p := by
    have h1 : ∑ p ∈ (G \ Q) \ P₀, I.cost p * v I μ p ≤ ∑ p ∈ G \ Q, I.cost p * v I μ p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ =>
        mul_nonneg (I.cost_pos p).le (v_nonneg I μ hμ p)
    refine le_trans ?_ h1
    unfold costSet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg1 := Finset.mem_sdiff.1 hg
    have hg2 := Finset.mem_sdiff.1 hg1.1
    have : s ≤ v I μ g := by
      rcases Finset.mem_insert.1 hg2.1 with rfl | hg3
      · exact le_rfl
      · exact hge g hg3 hg1.2
    nlinarith [I.cost_pos g]
  have hcost : costSet I (Q \ G) ≤ costSet I ((G \ Q) \ P₀) := by
    have e1 : costSet I (Q ∩ G) + costSet I (Q \ G) = costSet I Q :=
      Finset.sum_inter_add_sum_sdiff Q G I.cost
    have e2 : costSet I G = costSet I S' + I.cost p' := by
      rw [hG, costSet, Finset.sum_insert hp']; unfold costSet; ring
    have e3 : costSet I (G \ P₀) + costSet I P₀ = costSet I G :=
      Finset.sum_sdiff (hP0.trans (Finset.subset_insert _ _))
    have e4 : G \ P₀ ⊆ ((G \ Q) \ P₀) ∪ (Q ∩ G) := by
      intro x hx
      by_cases hxQ : x ∈ Q
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hxQ, (Finset.mem_sdiff.1 hx).1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, hxQ⟩, (Finset.mem_sdiff.1 hx).2⟩)
    have e5 := (costSet_mono I e4).trans (costSet_union_le I _ _)
    linarith
  have hQG : ∑ p ∈ Q ∩ G, I.cost p * v I μ p = ∑ p ∈ G ∩ Q, I.cost p * v I μ p := by
    rw [Finset.inter_comm]
  nlinarith [mul_le_mul_of_nonneg_left hcost hs]

end VGEff

end MixedPB

open MixedPB MixedPB.VGEff in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hshare : AvailableShare I B_G P₀ α)
    (h : IsValueGreedyOutcome I μ B_G P₀ Pstar) :
    (∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i Pstar) ∨
      ∃ p ∉ Pstar, ∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i (insert p Pstar) := by
  have hB := I.budget_pos
  have hαB : α * I.budget = B_G - costSet I P₀ := by rw [hshare]; field_simp
  rcases key I μ B_G P₀ h subset_rfl (fun g hg hgP => absurd hg hgP) with hT | hT
  · left
    intro Q _
    rw [hT]; exact welfare_mono I μ hμ (Finset.subset_univ Q)
  · obtain ⟨S', p', hsub, hP0, hp', hlt, hge, hle⟩ := hT
    have hex : ∀ Q, FeasibleAt I (α * I.budget) Q → W I μ Q ≤ W I μ (insert p' S') :=
      fun Q hQ => exchange I μ hμ P₀ S' p' (α * I.budget) hP0 hp' (by rw [hαB]; linarith)
        hge hle Q hQ
    by_cases hpT : p' ∈ Pstar
    · left
      intro Q hQ
      exact (hex Q hQ).trans (welfare_mono I μ hμ (Finset.insert_subset hpT hsub))
    · right
      exact ⟨p', hpT, fun Q hQ => (hex Q hQ).trans
        (welfare_mono I μ hμ (Finset.insert_subset_insert p' hsub))⟩

-- Prove2me | solution 1 for MixedPB.proposition_2_greedy_alpha_efficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:19.937938+00:00
-- url     : https://prove2.me/submissions/695d504a-9cf3-405a-9f7f-e96caa73d271

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

namespace MSProp2

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Number of supporters. -/
abbrev sup (I : Instance n P) (p : P) : ℕ := (supporters I p).card

theorem welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ p ∈ S, I.cost p * (sup I p : ℝ) := by
  unfold welfare costSatisfaction costSet
  have h1 : ∀ i, ∑ p ∈ S ∩ I.approvals i, I.cost p =
      ∑ p ∈ S, if i ∈ supporters I p then I.cost p else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext p; simp [supporters]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hf : Finset.univ.filter (fun i => i ∈ supporters I p) = supporters I p := by
    ext i; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem costSet_nonneg (I : Instance n P) (S : Finset P) : 0 ≤ costSet I S :=
  Finset.sum_nonneg fun p _ => (I.cost_pos p).le

theorem welfare_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    welfare I S ≤ welfare I T := by
  rw [welfare_eq, welfare_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ =>
    mul_nonneg (I.cost_pos p).le (Nat.cast_nonneg _)

theorem costSet_union_le (I : Instance n P) (S T : Finset P) :
    costSet I (S ∪ T) ≤ costSet I S + costSet I T := by
  unfold costSet
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := I.cost)
  have : 0 ≤ ∑ p ∈ S ∩ T, I.cost p := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  linarith

theorem costSet_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => (I.cost_pos p).le

theorem run_subset (I : Instance n P) (B : ℝ) {v : GreedyVariant} {S T : Finset P}
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop => exact subset_rfl
  | stop_early => exact subset_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert _ _).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert _ _).trans ih

theorem exists_argmax (I : Instance n P) (S : Finset P) (hS : S ≠ Finset.univ) :
    ∃ m, m ∉ S ∧ ∀ u, u ∉ S → sup I u ≤ sup I m := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro h; exact hS (Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ \ S) (sup I) hne
  refine ⟨m, (Finset.mem_sdiff.1 hm).2, fun u hu => hmax u (by simp [hu])⟩

/-- The key invariant of a Greedy run: it reaches a state `S'` whose most supported
unselected project `p'` is unaffordable, and every project added to `P₀` so far has at
least the support of `p'`. -/
theorem key (I : Instance n P) (B : ℝ) (P₀ : Finset P) {v : GreedyVariant} {S T : Finset P}
    (h : GreedyRun I B v S T) :
    P₀ ⊆ S → (∀ g ∈ S, g ∉ P₀ → ∀ u, u ∉ S → sup I u ≤ sup I g) →
    T = Finset.univ ∨ ∃ S' p', S' ⊆ T ∧ P₀ ⊆ S' ∧ p' ∉ S' ∧
      B < costSet I S' + I.cost p' ∧
      (∀ g ∈ S', g ∉ P₀ → sup I p' ≤ sup I g) ∧ (∀ u, u ∉ S' → sup I u ≤ sup I p') := by
  induction h with
  | stop S hstop =>
    intro hP0 hinv
    by_cases hS : S = Finset.univ
    · exact Or.inl hS
    · obtain ⟨m, hm, hmax⟩ := exists_argmax I S hS
      exact Or.inr ⟨S, m, subset_rfl, hP0, hm, hstop m hm,
        fun g hg hgP => hinv g hg hgP m hm, hmax⟩
  | stop_early S p _ hmax hunaff =>
    intro hP0 hinv
    exact Or.inr ⟨S, p, subset_rfl, hP0, hmax.1, hunaff,
      fun g hg hgP => hinv g hg hgP p hmax.1, hmax.2⟩
  | step_standard S T p _ hmax hrest ih =>
    intro hP0 hinv
    have hS : S ≠ Finset.univ := fun h => hmax.1.1 (h ▸ Finset.mem_univ p)
    obtain ⟨m, hm, hmmax⟩ := exists_argmax I S hS
    by_cases haff : costSet I S + I.cost m ≤ B
    · have hmp : sup I m ≤ sup I p := hmax.2 m ⟨hm, haff⟩
      apply ih (hP0.trans (Finset.subset_insert _ _))
      intro g hg hgP u hu
      have hu' : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 hg with rfl | hg'
      · exact (hmmax u hu').trans hmp
      · exact hinv g hg' hgP u hu'
    · push_neg at haff
      exact Or.inr ⟨S, m, (Finset.subset_insert _ _).trans (run_subset I B hrest), hP0, hm,
        haff, fun g hg hgP => hinv g hg hgP m hm, hmmax⟩
  | step_early S T p _ hmax _ hrest ih =>
    intro hP0 hinv
    apply ih (hP0.trans (Finset.subset_insert _ _))
    intro g hg hgP u hu
    have hu' : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hg with rfl | hg'
    · exact hmax.2 u hu'
    · exact hinv g hg' hgP u hu'

/-- Fractional-knapsack exchange. -/
theorem exchange (I : Instance n P) (P₀ S' : Finset P) (p' : P) (W : ℝ)
    (hP0 : P₀ ⊆ S') (hp' : p' ∉ S')
    (hW : W < costSet I S' + I.cost p' - costSet I P₀)
    (hge : ∀ g ∈ S', g ∉ P₀ → sup I p' ≤ sup I g)
    (hle : ∀ u, u ∉ S' → sup I u ≤ sup I p')
    (Q : Finset P) (hQ : costSet I Q ≤ W) :
    welfare I Q ≤ welfare I (insert p' S') := by
  set G := insert p' S' with hG
  set s : ℝ := (sup I p' : ℝ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  rw [welfare_eq, welfare_eq]
  -- split Q
  have hQsplit := Finset.sum_inter_add_sum_sdiff Q G (fun p => I.cost p * (sup I p : ℝ))
  have hGsplit := Finset.sum_inter_add_sum_sdiff G Q (fun p => I.cost p * (sup I p : ℝ))
  rw [Finset.inter_comm] at hGsplit
  -- outside part of Q has support ≤ s
  have hout : ∑ p ∈ Q \ G, I.cost p * (sup I p : ℝ) ≤ s * costSet I (Q \ G) := by
    unfold costSet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' : u ∉ S' := fun h => (Finset.mem_sdiff.1 hu).2 (Finset.mem_insert_of_mem h)
    have : (sup I u : ℝ) ≤ s := by
      show (sup I u : ℝ) ≤ (sup I p' : ℝ); exact_mod_cast hle u hu'
    nlinarith [I.cost_pos u]
  -- the part of G outside Q and P₀ has support ≥ s
  have hin : s * costSet I ((G \ Q) \ P₀) ≤ ∑ p ∈ G \ Q, I.cost p * (sup I p : ℝ) := by
    have h1 : ∑ p ∈ (G \ Q) \ P₀, I.cost p * (sup I p : ℝ) ≤
        ∑ p ∈ G \ Q, I.cost p * (sup I p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ =>
        mul_nonneg (I.cost_pos p).le (Nat.cast_nonneg _)
    refine le_trans ?_ h1
    unfold costSet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg1 := Finset.mem_sdiff.1 hg
    have hg2 := Finset.mem_sdiff.1 hg1.1
    have : s ≤ (sup I g : ℝ) := by
      rcases Finset.mem_insert.1 hg2.1 with rfl | hg3
      · exact le_rfl
      · show (sup I p' : ℝ) ≤ (sup I g : ℝ); exact_mod_cast hge g hg3 hg1.2
    nlinarith [I.cost_pos g]
  -- cost comparison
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
  have hQG : ∑ p ∈ Q ∩ G, I.cost p * (sup I p : ℝ) = ∑ p ∈ G ∩ Q, I.cost p * (sup I p : ℝ) := by
    rw [Finset.inter_comm]
  nlinarith [mul_le_mul_of_nonneg_left hcost hs]

theorem greedy_efficient (I : Instance n P) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hinput : AdmissibleRuleInput I B_G P₀) (hshare : AvailableShare I B_G P₀ α)
    {v : GreedyVariant} (h : GreedyRun I B_G v P₀ Pstar) :
    EfficientUpToOne I (α * I.budget) Pstar := by
  have hB := I.budget_pos
  have hαB : α * I.budget = B_G - costSet I P₀ := by rw [hshare]; field_simp
  rcases key I B_G P₀ h subset_rfl (fun g hg hgP => absurd hg hgP) with hT | hT
  · left
    intro Q _
    rw [hT]; exact welfare_mono I (Finset.subset_univ Q)
  · obtain ⟨S', p', hsub, hP0, hp', hlt, hge, hle⟩ := hT
    have hex : ∀ Q, FeasibleAt I (α * I.budget) Q → welfare I Q ≤ welfare I (insert p' S') :=
      fun Q hQ => exchange I P₀ S' p' (α * I.budget) hP0 hp' (by rw [hαB]; linarith) hge hle Q hQ
    by_cases hpT : p' ∈ Pstar
    · left
      intro Q hQ
      exact (hex Q hQ).trans (welfare_mono I (Finset.insert_subset hpT hsub))
    · right
      exact ⟨p', hpT, fun Q hQ => (hex Q hQ).trans
        (welfare_mono I (Finset.insert_subset_insert p' hsub))⟩

end MSProp2

end MixedPB

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hinput : AdmissibleRuleInput I B_G P₀)
    (hshare : AvailableShare I B_G P₀ α) :
    (IsGreedyOutcome I .standard B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) ∧
    (IsGreedyOutcome I .earlyStopping B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) :=
  ⟨fun h => MSProp2.greedy_efficient I B_G α P₀ Pstar hinput hshare h,
    fun h => MSProp2.greedy_efficient I B_G α P₀ Pstar hinput hshare h⟩

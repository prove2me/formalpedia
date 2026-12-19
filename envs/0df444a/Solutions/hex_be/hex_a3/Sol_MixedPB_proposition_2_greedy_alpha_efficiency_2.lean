-- Prove2me | solution 2 for MixedPB.proposition_2_greedy_alpha_efficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:26:59.811488+00:00
-- url     : https://prove2.me/submissions/3d344bec-3c19-4a04-bd70-d0e863de815f

import Theorems.hex_87.hex_6d.Thm_MixedPB_greedy_efficient_up_to_one_among_outcomes_containing_preselection
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace Prop2ViaP0

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ q ∈ S, I.cost q * (supporters I q).card := by
  unfold welfare costSatisfaction costSet
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q
      = ∑ q ∈ S, if i ∈ supporters I q then I.cost q else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [supporters, Finset.mem_inter]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; ring

lemma welfare_mono (I : Instance n P) (S T : Finset P) (h : S ⊆ T) :
    welfare I S ≤ welfare I T := by
  rw [welfare_eq, welfare_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => mul_nonneg (I.cost_pos q).le (Nat.cast_nonneg _))

lemma cost_union_le (I : Instance n P) (A C : Finset P) :
    costSet I (A ∪ C) ≤ costSet I A + costSet I C := by
  unfold costSet
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := I.cost)
  have h0 : 0 ≤ ∑ q ∈ A ∩ C, I.cost q :=
    Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  linarith

lemma eff (I : Instance n P) (v : GreedyVariant) (B_G α : ℝ) (P₀ Q : Finset P)
    (hshare : AvailableShare I B_G P₀ α) (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    EfficientUpToOne I (α * I.budget) Q := by
  have hαB : α * I.budget = B_G - costSet I P₀ := by
    unfold AvailableShare at hshare
    rw [hshare]; field_simp [I.budget_pos.ne']
  have lift : ∀ Q', FeasibleAt I (α * I.budget) Q' →
      P₀ ⊆ Q' ∪ P₀ ∧ FeasibleAt I B_G (Q' ∪ P₀) ∧ welfare I Q' ≤ welfare I (Q' ∪ P₀) := by
    intro Q' hQ'
    refine ⟨Finset.subset_union_right, ?_, welfare_mono I _ _ Finset.subset_union_left⟩
    have h1 := cost_union_le I Q' P₀
    have h2 : costSet I Q' ≤ α * I.budget := hQ'
    show costSet I (Q' ∪ P₀) ≤ B_G
    linarith
  rcases greedy_efficient_up_to_one_among_outcomes_containing_preselection I v B_G P₀ Q hQ
    with h | ⟨p, hp, h⟩
  · left
    intro Q' hQ'
    obtain ⟨h0, hf, hw⟩ := lift Q' hQ'
    exact hw.trans (h _ h0 hf)
  · right
    refine ⟨p, hp, fun Q' hQ' => ?_⟩
    obtain ⟨h0, hf, hw⟩ := lift Q' hQ'
    exact hw.trans (h _ h0 hf)

end Prop2ViaP0

open Prop2ViaP0 in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hinput : AdmissibleRuleInput I B_G P₀)
    (hshare : AvailableShare I B_G P₀ α) :
    (IsGreedyOutcome I .standard B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) ∧
    (IsGreedyOutcome I .earlyStopping B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) :=
  ⟨eff I .standard B_G α P₀ Pstar hshare, eff I .earlyStopping B_G α P₀ Pstar hshare⟩

-- Prove2me | solution 1 for MajorityDepthThree.Exact.unit_clause_cost
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T09:07:50.858915+00:00
-- url     : https://prove2.me/submissions/9542e159-6a64-4262-ab85-a297dc53742f

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions
import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

namespace MajorityDepthThree.Exact

section
variable {α : Type} [DecidableEq α]

lemma uc_sum (A : Family α) (a : α) (hA : ∀ S ∈ A, a ∈ S) (h : Finset α → ℝ) :
    ∑ U ∈ setOne a A, h U = ∑ S ∈ A, h (S.erase a) := by
  classical
  have e : setOne a A = A.image (fun S => S.erase a) := by
    unfold setOne; congr 1; exact Finset.filter_true_of_mem hA
  rw [e, Finset.sum_image]
  intro S hS T hT hST
  have := congrArg (insert a) hST
  simpa [Finset.insert_erase (hA S hS), Finset.insert_erase (hA T hT)] using this

lemma uc_cost (A : Family α) (a : α) (hA : ∀ S ∈ A, a ∈ S) (rr : ℝ) (g : Weight α) :
    cost A rr (fun S => g (S.erase a)) = rr * cost (setOne a A) rr g := by
  unfold cost
  rw [uc_sum A a hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.card_erase_add_one (hA S hS), pow_succ]; ring

lemma uc_contr (A : Family α) (a : α) (hA : ∀ S ∈ A, a ∈ S) (qq : ℝ) (g : Weight α)
    (S : Finset α) (hS : a ∈ S) :
    contribution A qq (fun S => g (S.erase a)) S = contribution (setOne a A) qq g (S.erase a) := by
  classical
  unfold contribution
  rw [Finset.sum_filter, Finset.sum_filter, uc_sum A a hA]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUa := hA U hU
  have iff : U.erase a ⊆ S.erase a ↔ U ⊆ S := by
    constructor
    · intro h x hx
      by_cases hxa : x = a
      · subst hxa; exact hS
      · exact Finset.mem_of_mem_erase (h (Finset.mem_erase.2 ⟨hxa, hx⟩))
    · exact Finset.erase_subset_erase a
  by_cases hsub : U ⊆ S
  · rw [if_pos hsub, if_pos (iff.2 hsub)]
    congr 2
    rw [Finset.card_erase_of_mem hS, Finset.card_erase_of_mem hUa]
    have := Finset.card_le_card hsub
    have : 1 ≤ U.card := Finset.card_pos.2 ⟨a, hUa⟩
    omega
  · rw [if_neg hsub, if_neg (fun h => hsub (iff.1 h))]

lemma uc_feas (A : Family α) (a : α) (hA : ∀ S ∈ A, a ∈ S) (qq : ℝ) (g : Weight α) :
    CoverFeasible A qq (fun S => g (S.erase a)) ↔ CoverFeasible (setOne a A) qq g := by
  classical
  have e : setOne a A = A.image (fun S => S.erase a) := by
    unfold setOne; congr 1; exact Finset.filter_true_of_mem hA
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun U hU => ?_, fun S' hS' => ?_⟩
    · rw [e] at hU; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hU; exact h1 S hS
    · rw [e] at hS'; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hS'
      rw [← uc_contr A a hA qq g S (hA S hS)]; exact h2 S hS
  · rintro ⟨h1, h2⟩
    refine ⟨fun S hS => h1 _ (by rw [e]; exact Finset.mem_image_of_mem _ hS), fun S hS => ?_⟩
    rw [uc_contr A a hA qq g S (hA S hS)]
    exact h2 _ (by rw [e]; exact Finset.mem_image_of_mem _ hS)

lemma uc_feas_congr (A : Family α) (qq : ℝ) (f f' : Weight α) (h : ∀ S ∈ A, f S = f' S) :
    CoverFeasible A qq f ↔ CoverFeasible A qq f' := by
  classical
  have hc : ∀ S, contribution A qq f S = contribution A qq f' S := by
    intro S; unfold contribution
    exact Finset.sum_congr rfl fun U hU => by rw [h U (Finset.mem_filter.1 hU).1]
  unfold CoverFeasible
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun U hU => (h U hU) ▸ h1 U hU, fun S hS => (hc S) ▸ h2 S hS⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun U hU => (h U hU).symm ▸ h1 U hU, fun S hS => (hc S).symm ▸ h2 S hS⟩

lemma uc_main (A : Family α) (a : α) (hA : ∀ S ∈ A, a ∈ S) (rr qq : ℝ) (hr : 0 ≤ rr) :
    coverValue A rr qq = rr * coverValue (setOne a A) rr qq := by
  unfold coverValue
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hr]
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨cost (setOne a A) rr (fun U => f (insert a U)), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [← uc_feas A a hA]
      refine (uc_feas_congr A qq _ _ fun S hS => ?_).1 hf
      simp [Finset.insert_erase (hA S hS)]
    · rw [← uc_cost A a hA]
      unfold cost
      refine Finset.sum_congr rfl fun S hS => ?_
      simp [Finset.insert_erase (hA S hS)]
  · rintro ⟨w, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, (uc_feas A a hA qq g).2 hg, uc_cost A a hA rr g⟩

end

theorem unit_clause_cost' {α : Type} [DecidableEq α] (V : Finset α)
    (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F) (a : α)
    (ha : ({a}, ∅) ∈ F) :
    coverValue (transversals V F) r q = r * coverValue (setOne a (transversals V F)) r q ∧
    coverValue (transversals V F) r q / p ^ V.card =
      (1 / 2 : ℝ) * coverValue (setOne a (transversals V F)) r q / p ^ (V.card - 1) := by
  classical
  have hA : ∀ S ∈ transversals V F, a ∈ S := by
    intro S hS
    unfold transversals at hS
    have := (Finset.mem_filter.1 hS).2 _ ha
    rcases this with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp at hx; rw [← hx.2]; exact hx.1
    · simp at hx
  have hp : 0 < p := by unfold p; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 := uc_main (transversals V F) a hA r q hr
  refine ⟨h1, ?_⟩
  have haV : a ∈ V := (hv _ ha).1 (Finset.mem_singleton_self a)
  have hV : V.card = (V.card - 1) + 1 := by
    have := Finset.card_pos.2 ⟨a, haV⟩; omega
  rw [h1, hV, pow_succ, Nat.add_sub_cancel]
  unfold r
  field_simp

end MajorityDepthThree.Exact

open MajorityDepthThree.Exact

theorem solution {α : Type} [DecidableEq α] (V : Finset α)
    (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F) (a : α)
    (ha : ({a}, ∅) ∈ F) :
    coverValue (transversals V F) r q = r * coverValue (setOne a (transversals V F)) r q ∧
    coverValue (transversals V F) r q / p ^ V.card =
      (1 / 2 : ℝ) * coverValue (setOne a (transversals V F)) r q / p ^ (V.card - 1) :=
  unit_clause_cost' V F hv hm a ha

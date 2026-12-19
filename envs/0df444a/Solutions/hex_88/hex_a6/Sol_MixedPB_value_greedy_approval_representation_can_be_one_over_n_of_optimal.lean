-- Prove2me | solution 1 for MixedPB.value_greedy_approval_representation_can_be_one_over_n_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:29:22.718481+00:00
-- url     : https://prove2.me/submissions/a80784ae-5218-4f62-85ab-01eb1020bd52

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation

set_option autoImplicit false

namespace MixedPB
namespace VGRep

variable {n : ℕ} (hn : 0 < n)

/-- Project `y = 0` (cost 1) approved by everyone; project `a = 1` (cost `1/(2n)`) approved
by voter `0` only. Budget `1`. -/
noncomputable def inst : Instance n (Fin 2) where
  budget := 1
  approvals := fun i => if i = ⟨0, hn⟩ then {0, 1} else {0}
  cost := fun p => if p = 0 then 1 else 1 / (2 * (n : ℝ))
  n_pos := hn
  budget_pos := by norm_num
  cost_pos := fun p => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    split_ifs <;> positivity
  support_nonempty := fun p => ⟨⟨0, hn⟩, by fin_cases p <;> simp⟩

lemma npos (h : 0 < n) : (0 : ℝ) < n := by exact_mod_cast h

lemma sup0 : supporters (inst hn) 0 = Finset.univ := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

lemma sup1 : supporters (inst hn) 1 = {⟨0, hn⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

lemma c0 : (inst hn).cost 0 = 1 := by simp [inst]
lemma c1 : (inst hn).cost 1 = 1 / (2 * (n : ℝ)) := by simp [inst]

lemma aff0 : AffordableAt (inst hn) 1 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩
lemma aff1 : AffordableAt (inst hn) 1 ∅ 1 := by
  refine ⟨by simp, ?_⟩
  simp only [costSet, Finset.sum_empty, zero_add, c1]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]; linarith

lemma exh1 : ExhaustiveAt (inst hn) 1 {1} := by
  intro p hp
  fin_cases p
  · simp only [costSet, Finset.sum_singleton]
    rw [c1, show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, c0]
    have : (0 : ℝ) < 1 / (2 * n) := by have := npos hn; positivity
    linarith
  · simp at hp

lemma v0 : projectValue (inst hn) (fun _ => 1) 0 = n := by
  unfold projectValue; rw [sup0, c0]; simp
lemma v1 : projectValue (inst hn) (fun _ => 1) 1 = 2 * n := by
  unfold projectValue; rw [sup1, c1]; field_simp; simp

lemma from1 {U : Finset (Fin 2)} (h : ValueGreedyRun (inst hn) (fun _ => 1) 1 {1} U) : U = {1} := by
  cases h with
  | stop => rfl
  | step _ _ q haff =>
    exfalso
    have := exh1 hn q haff.1
    linarith [haff.2]

lemma run_any {U : Finset (Fin 2)} (h : ValueGreedyRun (inst hn) (fun _ => 1) 1 ∅ U) : U = {1} := by
  have hn' := npos hn
  cases h with
  | stop _ hstop =>
    exfalso
    have := hstop 1 (by simp); have := (aff1 hn).2; linarith
  | step _ _ p _ hmax hrest =>
    have hp : p = 1 := by
      by_contra hne
      have hp0 : p = 0 := by fin_cases p <;> simp_all
      subst hp0
      have := hmax 1 (aff1 hn); rw [v0, v1] at this; linarith
    subst hp
    exact from1 hn (by simpa using hrest)

lemma run_exists : ValueGreedyRun (inst hn) (fun _ => 1) 1 ∅ {1} := by
  have hn' := npos hn
  refine ValueGreedyRun.step ∅ {1} 1 (aff1 hn) (fun q _ => ?_) ?_
  · fin_cases q
    · show projectValue (inst hn) (fun _ => 1) 0 ≤ projectValue (inst hn) (fun _ => 1) 1
      rw [v0, v1]; linarith
    · exact le_rfl
  · simpa using (ValueGreedyRun.stop {1} (exh1 hn) : ValueGreedyRun (inst hn) (fun _ => 1) 1 {1} {1})

lemma rep1 : representedVoters (inst hn) {1} = {⟨0, hn⟩} := by
  ext i
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases h : i = ⟨0, hn⟩
  · simp [inst, h]
  · simp only [inst, if_false, h, iff_false]
    decide

lemma rep0 : representedVoters (inst hn) {0} = Finset.univ := by
  ext i
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

end VGRep
end MixedPB

open MixedPB MixedPB.VGRep in
theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsValueGreedyOutcome I (fun _ => 1) I.budget ∅ Q) ∧
      (∀ Q, IsValueGreedyOutcome I (fun _ => 1) I.budget ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by
  refine ⟨2, inst hn, ⟨{1}, run_exists hn⟩, ?_, ⟨{0}, ?_, rep0 hn⟩⟩
  · intro Q h
    rw [run_any hn h, rep1]; rfl
  · simp [costSet, inst]

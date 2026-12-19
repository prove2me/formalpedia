-- Prove2me | solution 1 for MixedPB.example_2_value_based_and_equal_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:26.374943+00:00
-- url     : https://prove2.me/submissions/a3a3c22a-cb0f-4980-8500-160f5b0b0292

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.Example2Lemma
open MixedPB

lemma rebal_opt (I : Instance 4 (Fin 3)) (π b : Fin 4 → ℝ) (L : ℝ)
    (hb : BudgetProfile I (1 / 4) b)
    (hend : IsMinimumEndowment π b L)
    (hopt : ∀ b' : Fin 4 → ℝ, ∀ L', BudgetProfile I (1 / 4) b' →
      IsMinimumEndowment π b' L' → L' ≤ L) :
    IsRebalanced I (1 / 4) π b := ⟨hb, L, hend, hopt⟩

end MixedPB.Example2Lemma

open MixedPB in
theorem solution (I : Instance 4 (Fin 3)) (hB : I.budget = 32) (hc : I.cost = ![18, 6, 9])
    (hA : I.approvals = ![{0, 2}, {0}, {0, 1, 2}, {1, 2}]) :
    IsThresholdValue I I.cost 32 {0, 1} 3 ∧
    valueBasedPayment I I.cost {0, 1} 3 = ![6, 6, 8, 2] ∧
    IsRebalanced I (1 / 4) ![6, 6, 8, 2] ![4 / 3, 4 / 3, 0, 16 / 3] ∧
    IsMinimumVoterBudgetShare I ![6, 6, 8, 2] ![4 / 3, 4 / 3, 0, 16 / 3] (11 / 12) ∧
    equalSplitPayment I {0, 1} = ![6, 6, 9, 3] ∧
    IsRebalanced I (1 / 4) ![6, 6, 9, 3] ![5 / 3, 5 / 3, 0, 14 / 3] ∧
    IsMinimumVoterBudgetShare I ![6, 6, 9, 3] ![5 / 3, 5 / 3, 0, 14 / 3] (23 / 24) := by
  have s0 : supporters I 0 = {0, 1, 2} := by simp only [supporters, hA]; decide
  have s1 : supporters I 1 = {2, 3} := by simp only [supporters, hA]; decide
  have s2 : supporters I 2 = {0, 2, 3} := by simp only [supporters, hA]; decide
  have c0 : I.cost 0 = 18 := by rw [hc]; rfl
  have c1 : I.cost 1 = 6 := by rw [hc]; rfl
  have c2 : I.cost 2 = 9 := by rw [hc]; rfl
  have v0 : projectValue I I.cost 0 = 3 := by
    rw [projectValue, s0, c0, show ({0, 1, 2} : Finset (Fin 4)).card = 3 from rfl]; norm_num
  have v1 : projectValue I I.cost 1 = 2 := by
    rw [projectValue, s1, c1, show ({2, 3} : Finset (Fin 4)).card = 2 from rfl]; norm_num
  have v2 : projectValue I I.cost 2 = 3 := by
    rw [projectValue, s2, c2, show ({0, 2, 3} : Finset (Fin 4)).card = 3 from rfl]; norm_num
  have hU : upperContour I I.cost {0, 1} 2 = {0} := by
    ext q; fin_cases q <;> simp [upperContour, v0, v1, v2] <;> norm_num
  have hel : ∀ q, ThresholdEligible I I.cost 32 {0, 1} q ↔ q = 2 := by
    intro q
    constructor
    · rintro ⟨hq, -⟩
      fin_cases q
      · simp at hq
      · simp at hq
      · rfl
    · rintro rfl
      refine ⟨by decide, ?_⟩
      rw [hU, costSet, Finset.sum_singleton, c0, c2]; norm_num
  have eV : IsMinimumEndowment (![6, 6, 8, 2] : Fin 4 → ℝ) ![4 / 3, 4 / 3, 0, 16 / 3] (22 / 3) :=
    ⟨fun i => by fin_cases i <;> simp <;> norm_num, 0, by simp; norm_num⟩
  have eE : IsMinimumEndowment (![6, 6, 9, 3] : Fin 4 → ℝ) ![5 / 3, 5 / 3, 0, 14 / 3] (23 / 3) :=
    ⟨fun i => by fin_cases i <;> simp <;> norm_num, 0, by simp; norm_num⟩
  refine ⟨Or.inr ⟨⟨2, (hel 2).2 rfl, v2⟩, fun q hq => by rw [(hel q).1 hq, v2]⟩,
    ?_, ?_, ⟨22 / 3, eV, by rw [hB]; norm_num⟩, ?_, ?_, ⟨23 / 3, eE, by rw [hB]; norm_num⟩⟩
  · funext i
    fin_cases i <;>
      simp [valueBasedPayment, hA, v0, v1, c0, c1, Finset.sum_insert, Finset.inter_insert_of_mem,
        Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem] <;> norm_num
  · refine ⟨⟨fun i => ?_, ?_⟩, 22 / 3, eV, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · rw [Fin.sum_univ_four, hB]; simp; norm_num
    · rintro b' L' ⟨hb0, hsum⟩ ⟨hL, -⟩
      rw [Fin.sum_univ_four, hB] at hsum
      have h0 := hL 0; have h1 := hL 1; have h3 := hL 3; have := hb0 2
      simp at h0 h1 h3
      linarith
  · funext i
    fin_cases i <;>
      simp [equalSplitPayment, hA, s0, s1, c0, c1, Finset.sum_insert] <;> norm_num
  · refine ⟨⟨fun i => ?_, ?_⟩, 23 / 3, eE, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · rw [Fin.sum_univ_four, hB]; simp; norm_num
    · rintro b' L' ⟨hb0, hsum⟩ ⟨hL, -⟩
      rw [Fin.sum_univ_four, hB] at hsum
      have h0 := hL 0; have h1 := hL 1; have h3 := hL 3; have := hb0 2
      simp at h0 h1 h3
      linarith

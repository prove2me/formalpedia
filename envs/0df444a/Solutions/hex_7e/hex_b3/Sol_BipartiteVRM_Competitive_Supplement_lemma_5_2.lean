-- Prove2me | solution 1 for BipartiteVRM.Competitive.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:00:04.61133+00:00
-- url     : https://prove2.me/submissions/fe23f054-19d1-44e2-bb64-14fafedba2de

import Definitions.hex_61.hex_74.Def_BipartiteVRM_Competitive_Supplement_Paths

open scoped BigOperators
open MatchingDelays.Linear (Instance Edge)
open BipartiteVRM.Competitive.Supplement

set_option autoImplicit false

theorem solution (D : Edge → ℝ) (γ : ℝ) (M : Matching) (hM : IsMatching M)
    (u v : ℕ) (huv : u ≠ v) (hu : ¬ saturated M u) (hv : ¬ saturated M v)
    (N : Matching) (hN : IsPerfectOn (pairVertices M u v) N) :
    weight D γ M N - weight D γ M M = netCost D γ M (symmD N M) := by
  classical
  have hsplitN : N = (N ∩ M) ∪ (N \ M) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsplitM : M = (N ∩ M) ∪ (M \ N) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisjN : Disjoint (N ∩ M) (N \ M) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_inter.mp he).2
  have hdisjM : Disjoint (N ∩ M) (M \ N) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_inter.mp he).1
  have hnew : symmD N M \ M = N \ M := by
    ext e
    simp only [symmD, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hold : symmD N M ∩ M = M \ N := by
    ext e
    simp only [symmD, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hwN : weight D γ M N =
      (∑ e ∈ N ∩ M, D e) + γ * (∑ e ∈ N \ M, D e) := by
    calc
      weight D γ M N =
          ∑ e ∈ (N ∩ M) ∪ (N \ M), if e ∈ M then D e else γ * D e :=
        congrArg (fun S : Matching => ∑ e ∈ S, if e ∈ M then D e else γ * D e) hsplitN
      _ = (∑ e ∈ N ∩ M, if e ∈ M then D e else γ * D e) +
          (∑ e ∈ N \ M, if e ∈ M then D e else γ * D e) :=
        Finset.sum_union hdisjN
      _ = (∑ e ∈ N ∩ M, D e) + γ * (∑ e ∈ N \ M, D e) := by
        rw [Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro e he
          exact if_pos (Finset.mem_inter.mp he).2
        · apply Finset.sum_congr rfl
          intro e he
          exact if_neg (Finset.mem_sdiff.mp he).2
  have hwM : weight D γ M M = ∑ e ∈ M, D e := by
    unfold weight
    apply Finset.sum_congr rfl
    intro e he
    exact if_pos he
  have hsumM : (∑ e ∈ M, D e) =
      (∑ e ∈ N ∩ M, D e) + (∑ e ∈ M \ N, D e) := by
    calc
      (∑ e ∈ M, D e) = ∑ e ∈ (N ∩ M) ∪ (M \ N), D e :=
        congrArg (fun S : Matching => ∑ e ∈ S, D e) hsplitM
      _ = (∑ e ∈ N ∩ M, D e) + (∑ e ∈ M \ N, D e) :=
        Finset.sum_union hdisjM
  unfold netCost
  rw [hnew, hold, hwN, hwM, hsumM]
  ring

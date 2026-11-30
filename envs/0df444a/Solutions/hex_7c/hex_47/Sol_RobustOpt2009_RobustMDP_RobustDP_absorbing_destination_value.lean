-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.absorbing_destination_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:06.684176+00:00
-- url     : https://prove2.me/submissions/545ba9a0-6056-41b1-bc0d-2a1ffd99ead6

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

namespace RDPAbs

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma sup_nonneg {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) :
    0 ≤ sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp' := hS hp
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : p j ≤ 1 := by
      rw [← hp'.2]; exact Finset.single_le_sum (fun i _ => hp'.1 i) (Finset.mem_univ j)
    rw [abs_of_nonneg (hv j)]
    nlinarith [hp'.1 j, hv j]
  obtain ⟨p, hp⟩ := hne
  have hp' := hS hp
  exact le_trans (Finset.sum_nonneg fun j _ => mul_nonneg (hp'.1 j) (hv j))
    (le_csSup hb ⟨p, hp, rfl⟩)

end RDPAbs

open RDPAbs in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (d : Fin n) (a0 : Fin m)
    (hc : ∀ t i a, 0 ≤ M.cost t i a) (hT : ∀ i, 0 ≤ M.terminal i) (hTd : M.terminal d = 0)
    (hcd : ∀ t, M.cost t d a0 = 0) (habs : ∀ t, M.rows t d a0 ⊆ {Robust.pointMass d}) :
    (∀ (t : ℕ) (i : Fin n), 0 ≤ Robust.robustValue M t i) ∧
      ∀ t : ℕ, Robust.robustValue M t d = 0 := by
  have : Nonempty (Fin m) := ⟨a0⟩
  have key : ∀ k t, N ≤ t + k →
      (∀ i, 0 ≤ Robust.robustValue M t i) ∧ Robust.robustValue M t d = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rw [rv_ge M t (by omega)]; exact ⟨hT, hTd⟩
    | succ k ih =>
      intro t ht
      by_cases h : t < N
      · obtain ⟨ih1, ih2⟩ := ih (t + 1) (by omega)
        rw [rv_lt M t h]
        have hQ : ∀ i a, 0 ≤ Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
          intro i a
          unfold Robust.actionValue
          exact add_nonneg (hc _ _ _) (sup_nonneg _ (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _) _ ih1)
        refine ⟨fun i => le_ciInf fun a => hQ i a, ?_⟩
        show (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ d a (Robust.robustValue M (t + 1))) = 0
        have hrow : M.rows ⟨t, h⟩ d a0 = {Robust.pointMass d} := by
          obtain ⟨p, hp⟩ := M.rows_nonempty ⟨t, h⟩ d a0
          have := habs ⟨t, h⟩ hp
          rw [Set.mem_singleton_iff] at this
          subst this
          exact Set.Subset.antisymm (habs ⟨t, h⟩) (Set.singleton_subset_iff.mpr hp)
        have hQ0 : Robust.actionValue M ⟨t, h⟩ d a0 (Robust.robustValue M (t + 1)) = 0 := by
          unfold Robust.actionValue
          rw [hrow, Set.image_singleton, csSup_singleton, hcd]
          simp [Robust.pointMass, ih2]
        apply le_antisymm
        · rw [← hQ0]
          exact ciInf_le (Set.finite_range _).bddBelow a0
        · exact le_ciInf fun a => hQ d a
      · rw [rv_ge M t h]; exact ⟨hT, hTd⟩
  exact ⟨fun t => (key N t (by omega)).1, fun t => (key N t (by omega)).2⟩

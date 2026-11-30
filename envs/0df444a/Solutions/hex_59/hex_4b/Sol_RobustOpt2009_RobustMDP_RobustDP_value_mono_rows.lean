-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_mono_rows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:38:32.334504+00:00
-- url     : https://prove2.me/submissions/67b1baa4-0610-4f16-9793-1edb46e655df

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPMono
open RobustOpt2009.RobustMDP

lemma bdd_simplex {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) := hS hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma actionValue_mono {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M.rows t i a ⊆ M'.rows t i a)
    (t : Fin N) (i : Fin n) (a : Fin m) (v v' : Fin n → ℝ) (hv : v ≤ v') :
    Robust.actionValue M t i a v ≤ Robust.actionValue M' t i a v' := by
  unfold Robust.actionValue
  have hc : M'.cost = M.cost := by
    have := congrArg Robust.Data.cost hD
    simpa using this
  rw [hc]
  refine add_le_add (le_refl _) ?_
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v' j) '' M'.rows t i a) := by
    refine ⟨∑ j, |v' j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex _ (M'.rows_simplex t i a) v' p hp
  apply csSup_le ((M.rows_nonempty t i a).image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := M.rows_simplex t i a hp
  refine le_trans ?_ (le_csSup hb ⟨p, hrows t i a hp, rfl⟩)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hpS.1 j)

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

end RDPMono

open RobustOpt2009.RobustMDP RDPMono in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M.rows t i a ⊆ M'.rows t i a) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M u t ≤ Robust.policyValue M' u t) := by
  have hT : M'.terminal = M.terminal := by
    have := congrArg Robust.Data.terminal hD
    simpa using this
  constructor
  · have key : ∀ k t, N ≤ t + k → Robust.robustValue M t ≤ Robust.robustValue M' t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rw [rv_ge M t (by omega), rv_ge M' t (by omega), hT]
      | succ k ih =>
        intro t ht
        by_cases h : t < N
        · rw [rv_lt M t h, rv_lt M' t h]
          intro i
          exact ciInf_mono (Set.finite_range _).bddBelow fun a =>
            actionValue_mono M M' hD hrows _ i a _ _ (ih (t + 1) (by omega))
        · rw [rv_ge M t h, rv_ge M' t h, hT]
    exact fun t => key N t (by omega)
  · intro u
    have key : ∀ k t, N ≤ t + k → Robust.policyValue M u t ≤ Robust.policyValue M' u t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rw [pv_ge M u t (by omega), pv_ge M' u t (by omega), hT]
      | succ k ih =>
        intro t ht
        by_cases h : t < N
        · rw [pv_lt M u t h, pv_lt M' u t h]
          intro i
          exact actionValue_mono M M' hD hrows _ i _ _ _ (ih (t + 1) (by omega))
        · rw [pv_ge M u t h, pv_ge M' u t h, hT]
    exact fun t => key N t (by omega)

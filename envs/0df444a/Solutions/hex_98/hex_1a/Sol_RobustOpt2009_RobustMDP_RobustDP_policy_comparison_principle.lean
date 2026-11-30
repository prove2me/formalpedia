-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policy_comparison_principle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:08.383149+00:00
-- url     : https://prove2.me/submissions/a8c4697b-0920-428c-9850-fd7c7c2eb34e

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPPC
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

lemma row_step {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w w' : Fin n → ℝ) (K : ℝ) (hw : ∀ j, w j ≤ w' j + K) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) + K := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) := by
    refine ⟨∑ j, |w' j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS w' p hp
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := hS hp
  have h1 : ∑ j, p j * w j ≤ ∑ j, p j * w' j + K := by
    calc ∑ j, p j * w j ≤ ∑ j, p j * (w' j + K) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)
      _ = ∑ j, p j * w' j + K * ∑ j, p j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, p j * w' j + K := by rw [hpS.2, mul_one]
  exact le_trans h1 (add_le_add (le_csSup hb ⟨p, hp, rfl⟩) (le_refl K))


lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

lemma av_mono {n m N : ℕ} (M : Robust.Model n m N) (t : Fin N) (i : Fin n) (a : Fin m)
    (v w : Fin n → ℝ) (h : ∀ j, v j ≤ w j) :
    Robust.actionValue M t i a v ≤ Robust.actionValue M t i a w := by
  unfold Robust.actionValue
  have := row_step (M.rows t i a) (M.rows_nonempty t i a) (M.rows_simplex t i a) v w 0
    (fun j => by simpa using h j)
  linarith

end RDPPC

open RobustOpt2009.RobustMDP RDPPC in
theorem solution {n m N : ℕ} (M : Robust.Model n m N)
    (u : Robust.Control n m N) (w : ℕ → Fin n → ℝ) :
    ((∀ t, N ≤ t → ∀ i, w t i ≤ M.terminal i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i ≤ Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))) →
      ∀ (t : ℕ) (i : Fin n), w t i ≤ Robust.policyValue M u t i) ∧
    ((∀ t, N ≤ t → ∀ i, M.terminal i ≤ w t i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1)) ≤ w t i) →
      ∀ (t : ℕ) (i : Fin n), Robust.policyValue M u t i ≤ w t i) := by
  constructor
  · intro hT hrec
    have key : ∀ k t, N ≤ t + k → ∀ i, w t i ≤ Robust.policyValue M u t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [pv_ge M u t (by omega)]; exact hT t (by omega) i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [pv_lt M u t h]
          exact (hrec t h i).trans (av_mono M _ i _ _ _ fun j => ih (t + 1) (by omega) j)
        · rw [pv_ge M u t h]; exact hT t (by omega) i
    exact fun t i => key N t (by omega) i
  · intro hT hrec
    have key : ∀ k t, N ≤ t + k → ∀ i, Robust.policyValue M u t i ≤ w t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [pv_ge M u t (by omega)]; exact hT t (by omega) i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [pv_lt M u t h]
          exact (av_mono M _ i _ _ _ fun j => ih (t + 1) (by omega) j).trans (hrec t h i)
        · rw [pv_ge M u t h]; exact hT t (by omega) i
    exact fun t i => key N t (by omega) i

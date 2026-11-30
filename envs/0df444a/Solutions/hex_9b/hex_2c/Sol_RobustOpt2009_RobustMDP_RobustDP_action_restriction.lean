-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.action_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:19:28.858356+00:00
-- url     : https://prove2.me/submissions/b8a052ee-5411-4e96-ba7c-4052c1a1af08

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPAX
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

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]


lemma av_mono {n m N : ℕ} (M : Robust.Model n m N) (t : Fin N) (i : Fin n) (a : Fin m)
    (v w : Fin n → ℝ) (h : ∀ j, v j ≤ w j) :
    Robust.actionValue M t i a v ≤ Robust.actionValue M t i a w := by
  unfold Robust.actionValue
  have := row_step (M.rows t i a) (M.rows_nonempty t i a) (M.rows_simplex t i a) v w 0
    (fun j => by simpa using h j)
  linarith

end RDPAX

open RobustOpt2009.RobustMDP RDPAX in
theorem solution {n m m' N : ℕ} [Nonempty (Fin m)] [Nonempty (Fin m')]
    (M : Robust.Model n m N) (M' : Robust.Model n m' N) (φ : Fin N → Fin n → Fin m' → Fin m)
    (hc : ∀ t i a', M'.cost t i a' = M.cost t i (φ t i a'))
    (hr : ∀ t i a', M'.rows t i a' = M.rows t i (φ t i a'))
    (hT : M'.terminal = M.terminal) :
    (∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ Robust.robustValue M' t i) ∧
    ((∀ t i, Function.Surjective (φ t i)) →
      ∀ t : ℕ, Robust.robustValue M' t = Robust.robustValue M t) := by
  have hav : ∀ t i a' v, Robust.actionValue M' t i a' v = Robust.actionValue M t i (φ t i a') v := by
    intro t i a' v
    simp only [Robust.actionValue, hc, hr]
  have up : ∀ (t : ℕ), (∀ i, Robust.robustValue M t i ≤ Robust.robustValue M' t i) := by
    have key : ∀ k t, N ≤ t + k → ∀ i, Robust.robustValue M t i ≤ Robust.robustValue M' t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [rv_ge M t (by omega), rv_ge M' t (by omega), hT]
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · have e1 : Robust.robustValue M t i =
              ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) :=
            congrFun (rv_lt M t h) i
          have e2 : Robust.robustValue M' t i =
              ⨅ a' : Fin m', Robust.actionValue M ⟨t, h⟩ i (φ ⟨t, h⟩ i a') (Robust.robustValue M' (t + 1)) := by
            rw [congrFun (rv_lt M' t h) i]
            exact iInf_congr fun a' => hav _ i a' _
          rw [e1, e2]
          refine le_ciInf fun a' => ?_
          exact (ciInf_le (Set.finite_range _).bddBelow (φ ⟨t, h⟩ i a')).trans
            (av_mono M _ i _ _ _ fun j => ih (t + 1) (by omega) j)
        · rw [rv_ge M t h, rv_ge M' t h, hT]
    exact fun t i => key N t (by omega) i
  refine ⟨up, fun hs => ?_⟩
  have down : ∀ k t, N ≤ t + k → ∀ i, Robust.robustValue M' t i ≤ Robust.robustValue M t i := by
    intro k
    induction k with
    | zero => intro t ht i; rw [rv_ge M t (by omega), rv_ge M' t (by omega), hT]
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · have e1 : Robust.robustValue M t i =
            ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) :=
          congrFun (rv_lt M t h) i
        have e2 : Robust.robustValue M' t i =
            ⨅ a' : Fin m', Robust.actionValue M ⟨t, h⟩ i (φ ⟨t, h⟩ i a') (Robust.robustValue M' (t + 1)) := by
          rw [congrFun (rv_lt M' t h) i]
          exact iInf_congr fun a' => hav _ i a' _
        rw [e1, e2]
        refine le_ciInf fun a => ?_
        obtain ⟨a', ha'⟩ := hs ⟨t, h⟩ i a
        refine (ciInf_le (Set.finite_range _).bddBelow a').trans ?_
        rw [ha']
        exact av_mono M _ i _ _ _ fun j => ih (t + 1) (by omega) j
      · rw [rv_ge M t h, rv_ge M' t h, hT]
  intro t
  funext i
  exact le_antisymm (down N t (by omega) i) (up t i)

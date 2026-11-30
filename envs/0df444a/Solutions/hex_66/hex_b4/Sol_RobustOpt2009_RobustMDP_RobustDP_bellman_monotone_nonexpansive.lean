-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.bellman_monotone_nonexpansive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:10.556213+00:00
-- url     : https://prove2.me/submissions/85ea1b1b-8866-4164-830d-6bba8941932c

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPBell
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

lemma av_step {n m N : ℕ} (M : Robust.Model n m N) (t : Fin N) (i : Fin n) (a : Fin m)
    (v w : Fin n → ℝ) (K : ℝ) (h : ∀ j, v j ≤ w j + K) :
    Robust.actionValue M t i a v ≤ Robust.actionValue M t i a w + K := by
  unfold Robust.actionValue
  have := row_step (M.rows t i a) (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _) v w K h
  linarith

lemma inf_step {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) (t : Fin N) (i : Fin n)
    (v w : Fin n → ℝ) (K : ℝ) (h : ∀ j, v j ≤ w j + K) :
    (⨅ a : Fin m, Robust.actionValue M t i a v) ≤ (⨅ a : Fin m, Robust.actionValue M t i a w) + K := by
  have : (⨅ a : Fin m, Robust.actionValue M t i a v) - K ≤ ⨅ a : Fin m, Robust.actionValue M t i a w := by
    apply le_ciInf
    intro a
    have h1 := ciInf_le (Set.finite_range fun a : Fin m => Robust.actionValue M t i a v).bddBelow a
    have h2 := av_step M t i a v w K h
    linarith
  linarith

end RDPBell

open RobustOpt2009.RobustMDP RDPBell in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : Fin N) (v w : Fin n → ℝ) :
    ((∀ j, v j ≤ w j) → ∀ i : Fin n,
      (⨅ a : Fin m, Robust.actionValue M t i a v) ≤ ⨅ a : Fin m, Robust.actionValue M t i a w) ∧
    (∀ K : ℝ, (∀ j, |v j - w j| ≤ K) → ∀ i : Fin n,
      |(⨅ a : Fin m, Robust.actionValue M t i a v) - ⨅ a : Fin m, Robust.actionValue M t i a w| ≤ K) ∧
    (∀ K : ℝ, (∀ j, |v j - w j| ≤ K) → ∀ (i : Fin n) (a : Fin m),
      |Robust.actionValue M t i a v - Robust.actionValue M t i a w| ≤ K) := by
  refine ⟨fun h i => ?_, fun K h i => ?_, fun K h i a => ?_⟩
  · have := inf_step M t i v w 0 (fun j => by linarith [h j])
    linarith
  · have h1 := inf_step M t i v w K (fun j => by linarith [(abs_le.mp (h j)).2])
    have h2 := inf_step M t i w v K (fun j => by linarith [(abs_le.mp (h j)).1])
    rw [abs_le]; constructor <;> linarith
  · have h1 := av_step M t i a v w K (fun j => by linarith [(abs_le.mp (h j)).2])
    have h2 := av_step M t i a w v K (fun j => by linarith [(abs_le.mp (h j)).1])
    rw [abs_le]; constructor <;> linarith

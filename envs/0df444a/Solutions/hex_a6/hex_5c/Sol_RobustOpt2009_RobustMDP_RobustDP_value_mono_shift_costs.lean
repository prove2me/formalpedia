-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_mono_shift_costs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:05.837125+00:00
-- url     : https://prove2.me/submissions/5c7fd851-95f0-4bc4-92f6-0bd114aff9ad

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPShift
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

lemma one_sided {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (ε δ : ℝ)
    (hc : ∀ t i a, M.cost t i a ≤ M'.cost t i a + ε)
    (hT : ∀ i, M.terminal i ≤ M'.terminal i + δ) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.robustValue M' t i + (δ + ((N - t : ℕ) : ℝ) * ε) := by
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      Robust.robustValue M t i ≤ Robust.robustValue M' t i + (δ + ((N - t : ℕ) : ℝ) * ε) := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [rv_ge M t (by omega), rv_ge M' t (by omega), show N - t = 0 by omega]
      simpa using hT i
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · rw [rv_lt M t h, rv_lt M' t h]
        have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        set C := δ + ((N - t : ℕ) : ℝ) * ε with hC
        have hA : ∀ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) ≤
            Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1)) + C := by
          intro a
          unfold Robust.actionValue
          have hr := row_step (M.rows ⟨t, h⟩ i a) (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _)
            (Robust.robustValue M (t + 1)) (Robust.robustValue M' (t + 1))
            (δ + ((N - (t + 1) : ℕ) : ℝ) * ε) (ih (t + 1) (by omega))
          rw [hrows]
          have := hc ⟨t, h⟩ i a
          rw [hC, hN]
          linarith
        show (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))) ≤
          (⨅ a : Fin m, Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1))) + C
        have : (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))) - C ≤
            ⨅ a : Fin m, Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1)) := by
          apply le_ciInf
          intro a
          have := ciInf_le (Set.finite_range fun a : Fin m =>
            Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))).bddBelow a
          have := hA a
          linarith
        linarith
      · rw [rv_ge M t h, rv_ge M' t h, show N - t = 0 by omega]
        simpa using hT i
  exact fun t => key N t (by omega)

end RDPShift

open RobustOpt2009.RobustMDP RDPShift in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) :
    ((∀ t i a, M.cost t i a ≤ M'.cost t i a) → (∀ i, M.terminal i ≤ M'.terminal i) →
      ∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ κ : ℝ, M'.cost = M.cost → (∀ i, M'.terminal i = M.terminal i + κ) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M' t i = Robust.robustValue M t i + κ) := by
  constructor
  · intro hc hT t i
    have := one_sided M M' hrows 0 0 (fun t i a => by linarith [hc t i a])
      (fun i => by linarith [hT i]) t i
    simpa using this
  · intro κ hc hT t i
    have h1 := one_sided M M' hrows 0 (-κ) (fun t i a => by rw [hc]; linarith)
      (fun i => by rw [hT i]; linarith) t i
    have h2 := one_sided M' M hrows.symm 0 κ (fun t i a => by rw [hc]; linarith)
      (fun i => by rw [hT i]) t i
    simp only [mul_zero, add_zero] at h1 h2
    linarith

-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.rows_perturbation_span
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:00:56.677298+00:00
-- url     : https://prove2.me/submissions/0a0b6b2f-06f1-4287-af94-492f8585390f

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPRPS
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


lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

/-- Row maximum over a δ-perturbed set, span version. -/
lemma row_perturb {n : ℕ} (S S' : Set (Fin n → ℝ)) (hne' : S'.Nonempty)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (hS' : S' ⊆ stdSimplex ℝ (Fin n)) (δ Sp : ℝ) (i0 : Fin n)
    (h : ∀ q ∈ S', ∃ p ∈ S, ∑ j, |q j - p j| ≤ δ) (w : Fin n → ℝ) (hw : ∀ j k, |w j - w k| ≤ Sp) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S') ≤
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) + δ * Sp / 2 := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
    refine ⟨∑ j, |w j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS w p hp
  have hSp : 0 ≤ Sp := (abs_nonneg _).trans (hw i0 i0)
  obtain ⟨jM, -, hjM⟩ := Finset.exists_max_image Finset.univ w ⟨i0, Finset.mem_univ _⟩
  obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ w ⟨i0, Finset.mem_univ _⟩
  set κ := (w jM + w jm) / 2
  have hκ : ∀ j, |w j - κ| ≤ Sp / 2 := by
    intro j
    have h1 := hjM j (Finset.mem_univ _)
    have h2 := hjm j (Finset.mem_univ _)
    have h3 := (le_abs_self _).trans (hw jM jm)
    rw [abs_le]; constructor <;> simp only [κ] <;> linarith
  apply csSup_le (hne'.image _)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hpq⟩ := h q hq
  have hqs := hS' hq
  have hps := hS hp
  have h1 : ∑ j, q j * w j ≤ ∑ j, p j * w j + δ * Sp / 2 := by
    have e : ∑ j, q j * w j = ∑ j, p j * w j + ∑ j, (q j - p j) * (w j - κ) := by
      have : ∑ j, (q j - p j) * (w j - κ) =
          ∑ j, q j * w j - ∑ j, p j * w j - κ * ∑ j, q j + κ * ∑ j, p j := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hqs.2, hps.2]; ring
    have h2 : ∑ j, (q j - p j) * (w j - κ) ≤ ∑ j, |q j - p j| * (Sp / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc (q j - p j) * (w j - κ) ≤ |(q j - p j) * (w j - κ)| := le_abs_self _
        _ = |q j - p j| * |w j - κ| := abs_mul _ _
        _ ≤ |q j - p j| * (Sp / 2) := mul_le_mul_of_nonneg_left (hκ j) (abs_nonneg _)
    have h3 : ∑ j, |q j - p j| * (Sp / 2) ≤ δ * (Sp / 2) := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hpq (by linarith)
    linarith
  exact le_trans h1 (add_le_add (le_csSup hb ⟨p, hp, rfl⟩) le_rfl)

lemma av_step {n m N : ℕ} (M M' : Robust.Model n m N) (hD : M'.toData = M.toData) (δ B : ℝ)
    (hrows : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ)
    (t : Fin N) (i : Fin n) (a : Fin m) (v v' : Fin n → ℝ) (E : ℝ)
    (hv : ∀ j k, |v j - v k| ≤ B) (hvv : ∀ j, v' j ≤ v j + E) :
    Robust.actionValue M' t i a v' ≤ Robust.actionValue M t i a v + (E + δ * B / 2) := by
  have hc : M'.cost = M.cost := congrArg Robust.Data.cost hD
  unfold Robust.actionValue
  rw [hc]
  have s1 := row_step (M'.rows t i a) (M'.rows_nonempty t i a) (M'.rows_simplex t i a) v' v E hvv
  have s2 := row_perturb (M.rows t i a) (M'.rows t i a)
    (M'.rows_nonempty t i a) (M.rows_simplex t i a) (M'.rows_simplex t i a) δ B i (hrows t i a) v hv
  linarith

end RDPRPS

open RobustOpt2009.RobustMDP RDPRPS in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (δ B : ℝ)
    (hrows : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ) :
    ((∀ s j k, |Robust.robustValue M s j - Robust.robustValue M s k| ≤ B) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.robustValue M' t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * B / 2)) ∧
    (∀ u : Robust.Control n m N, (∀ s j k, |Robust.policyValue M u s j - Robust.policyValue M u s k| ≤ B) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.policyValue M' u t i ≤ Robust.policyValue M u t i + ((N - t : ℕ) : ℝ) * (δ * B / 2)) := by
  have hT : M'.terminal = M.terminal := congrArg Robust.Data.terminal hD
  constructor
  · intro hB
    have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.robustValue M' t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * B / 2) := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [rv_ge M' t (by omega), rv_ge M t (by omega), hT, show N - t = 0 by omega]; simp
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · have hN : ((N - t : ℕ) : ℝ) * (δ * B / 2) = ((N - (t + 1) : ℕ) : ℝ) * (δ * B / 2) + δ * B / 2 := by
            rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
          rw [rv_lt M' t h, rv_lt M t h, hN]
          show (⨅ a : Fin m, _) ≤ (⨅ a : Fin m, _) + _
          have hstep : ∀ a : Fin m,
              Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1)) ≤
                Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) +
                  (((N - (t + 1) : ℕ) : ℝ) * (δ * B / 2) + δ * B / 2) :=
            fun a => av_step M M' hD δ B hrows _ i a _ _ _ (hB (t + 1)) (ih (t + 1) (by omega))
          rw [ciInf_add (Set.finite_range _).bddBelow]
          exact ciInf_mono (Set.finite_range _).bddBelow hstep
        · rw [rv_ge M' t h, rv_ge M t h, hT, show N - t = 0 by omega]; simp
    exact fun t i => key N t (by omega) i
  · intro u hB
    have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.policyValue M' u t i ≤ Robust.policyValue M u t i + ((N - t : ℕ) : ℝ) * (δ * B / 2) := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [pv_ge M' u t (by omega), pv_ge M u t (by omega), hT, show N - t = 0 by omega]; simp
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · have hN : ((N - t : ℕ) : ℝ) * (δ * B / 2) = ((N - (t + 1) : ℕ) : ℝ) * (δ * B / 2) + δ * B / 2 := by
            rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
          rw [pv_lt M' u t h, pv_lt M u t h, hN]
          exact av_step M M' hD δ B hrows _ i _ _ _ _ (hB (t + 1)) (ih (t + 1) (by omega))
        · rw [pv_ge M' u t h, pv_ge M u t h, hT, show N - t = 0 by omega]; simp
    exact fun t i => key N t (by omega) i

-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_homogeneous_costs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:23:25.611603+00:00
-- url     : https://prove2.me/submissions/1cc45095-b3c5-4a46-ae58-62421e59a77c

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPHom
open RobustOpt2009.RobustMDP

lemma sup_scale {n : ℕ} (S : Set (Fin n → ℝ)) (v : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * (c * v j)) '' S) =
      c * sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  have hf : (fun p : Fin n → ℝ => ∑ j, p j * (c * v j)) =
      (fun x : ℝ => c • x) ∘ (fun p : Fin n → ℝ => ∑ j, p j * v j) := by
    funext p
    simp only [Function.comp, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf, Set.image_comp, Set.image_smul, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

lemma av_scale {n m N : ℕ} (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (c : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ t i a, M'.cost t i a = c * M.cost t i a)
    (t : Fin N) (i : Fin n) (a : Fin m) (v v' : Fin n → ℝ) (hv : ∀ j, v' j = c * v j) :
    Robust.actionValue M' t i a v' = c * Robust.actionValue M t i a v := by
  unfold Robust.actionValue
  have : v' = fun j => c * v j := funext hv
  rw [this, hrows, sup_scale _ _ c hc, hcost]
  ring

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

end RDPHom

open RobustOpt2009.RobustMDP RDPHom in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (c : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ t i a, M'.cost t i a = c * M.cost t i a)
    (hT : ∀ i, M'.terminal i = c * M.terminal i) :
    (∀ (t : ℕ) (i : Fin n), Robust.robustValue M' t i = c * Robust.robustValue M t i) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ) (i : Fin n),
      Robust.policyValue M' u t i = c * Robust.policyValue M u t i) := by
  constructor
  · have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.robustValue M' t i = c * Robust.robustValue M t i := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [rv_ge M' t (by omega), rv_ge M t (by omega)]; exact hT i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [rv_lt M' t h, rv_lt M t h]
          show (⨅ a : Fin m, Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1))) =
            c * ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))
          rw [Real.mul_iInf_of_nonneg hc]
          exact iInf_congr fun a =>
            av_scale M M' hrows c hc hcost ⟨t, h⟩ i a _ _ (ih (t + 1) (by omega))
        · rw [rv_ge M' t h, rv_ge M t h]; exact hT i
    exact fun t => key N t (by omega)
  · intro u
    have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.policyValue M' u t i = c * Robust.policyValue M u t i := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [pv_ge M' u t (by omega), pv_ge M u t (by omega)]; exact hT i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [pv_lt M' u t h, pv_lt M u t h]
          exact av_scale M M' hrows c hc hcost ⟨t, h⟩ i _ _ _ (ih (t + 1) (by omega))
        · rw [pv_ge M' u t h, pv_ge M u t h]; exact hT i
    exact fun t => key N t (by omega)

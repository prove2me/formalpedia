-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.time_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:52:20.319855+00:00
-- url     : https://prove2.me/submissions/7d15ad4b-f36a-4d2b-b8de-0b7f0f8d891c

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

lemma RDPTS.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPTS.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma RDPTS.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPTS.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPTS in
theorem solution {n m N k : ℕ} (M : Robust.Model n m N) (M' : Robust.Model n m (N + k))
    (hc : ∀ (t : ℕ) (h : t < N), M'.cost ⟨t + k, by omega⟩ = M.cost ⟨t, h⟩)
    (hr : ∀ (t : ℕ) (h : t < N), M'.rows ⟨t + k, by omega⟩ = M.rows ⟨t, h⟩)
    (hT : M'.terminal = M.terminal) :
    (∀ t : ℕ, Robust.robustValue M' (t + k) = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (u' : Robust.Control n m (N + k)),
      (∀ (t : ℕ) (h : t < N), u' ⟨t + k, by omega⟩ = u ⟨t, h⟩) →
      ∀ t : ℕ, Robust.policyValue M' u' (t + k) = Robust.policyValue M u t) := by
  have hav : ∀ (t : ℕ) (h : t < N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ),
      Robust.actionValue M' ⟨t + k, by omega⟩ i a v = Robust.actionValue M ⟨t, h⟩ i a v := by
    intro t h i a v
    simp only [Robust.actionValue, hc t h, hr t h]
  constructor
  · have key : ∀ r t, N ≤ t + r → Robust.robustValue M' (t + k) = Robust.robustValue M t := by
      intro r
      induction r with
      | zero =>
        intro t ht
        rw [rv_ge M' (t + k) (by omega), rv_ge M t (by omega), hT]
      | succ r ih =>
        intro t ht
        by_cases h : t < N
        · rw [rv_lt M' (t + k) (by omega), rv_lt M t h]
          funext i
          have e : t + k + 1 = (t + 1) + k := by omega
          simp only [e, ih (t + 1) (by omega)]
          exact iInf_congr fun a => hav t h i a _
        · rw [rv_ge M' (t + k) (by omega), rv_ge M t h, hT]
    exact fun t => key N t (by omega)
  · intro u u' hu
    have key : ∀ r t, N ≤ t + r → Robust.policyValue M' u' (t + k) = Robust.policyValue M u t := by
      intro r
      induction r with
      | zero =>
        intro t ht
        rw [pv_ge M' u' (t + k) (by omega), pv_ge M u t (by omega), hT]
      | succ r ih =>
        intro t ht
        by_cases h : t < N
        · rw [pv_lt M' u' (t + k) (by omega), pv_lt M u t h]
          funext i
          have e : t + k + 1 = (t + 1) + k := by omega
          simp only [e, ih (t + 1) (by omega), hu t h]
          exact hav t h i _ _
        · rw [pv_ge M' u' (t + k) (by omega), pv_ge M u t h, hT]
    exact fun t => key N t (by omega)

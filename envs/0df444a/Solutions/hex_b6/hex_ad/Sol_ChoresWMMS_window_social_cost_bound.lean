-- Prove2me | solution 1 for ChoresWMMS.window_social_cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:12:59.690902+00:00
-- url     : https://prove2.me/submissions/d9a3bfa5-69d1-4d45-b5ac-ec9f62ca8662

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace SCB

open Finset

variable {n m : ℕ}

theorem sc_eq (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (h : ℕ) :
    socialCost I own h univ =
      ∑ e ∈ univ.filter (fun e : Fin m => e.val + 1 ≤ h), (own e).elim 0 (fun b => I.v b e) := by
  unfold socialCost Instance.cost bundleAfter
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  split_ifs with hh
  · cases hoe : own e with
    | none => simp
    | some b =>
      simp only [Option.elim, Option.some.injEq, hh, true_and]
      rw [Finset.sum_ite_eq]
      simp
  · apply sum_eq_zero
    intro a _
    rw [if_neg (fun h' => hh h'.1)]

end SCB
end ChoresWMMS

open ChoresWMMS ChoresWMMS.SCB Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) :
    (∀ h : ℕ, socialCost I own h univ =
      ∑ e ∈ univ.filter (fun e : Fin m => e.val + 1 ≤ h), (own e).elim 0 (fun b => I.v b e)) ∧
    ∀ (a : Fin n) (h₁ h₂ : ℕ), 1 ≤ h₁ → h₁ ≤ h₂ + 1 →
      (∀ e ∈ itemInterval (m := m) h₁ h₂, a ∈ activeSet I own e) →
      socialCost I own h₂ univ - socialCost I own (h₁ - 1) univ ≤
        I.cost a (itemInterval h₁ h₂) := by
  refine ⟨sc_eq I own, ?_⟩
  intro a h₁ h₂ hh1 hh12 hact
  rw [sc_eq, sc_eq]
  have hsplit : univ.filter (fun e : Fin m => e.val + 1 ≤ h₂) =
      univ.filter (fun e : Fin m => e.val + 1 ≤ h₁ - 1) ∪ itemInterval h₁ h₂ := by
    ext e; simp only [itemInterval, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj : Disjoint (univ.filter (fun e : Fin m => e.val + 1 ≤ h₁ - 1))
      (itemInterval (m := m) h₁ h₂) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [itemInterval, mem_filter, mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]
  unfold Instance.cost
  apply sum_le_sum
  intro e he
  have ha := hact e he
  rcases hrun e with ⟨hemp, _⟩ | ⟨b, _, hob, hmin, _⟩
  · rw [hemp] at ha; simp at ha
  · rw [hob]
    exact hmin a ha

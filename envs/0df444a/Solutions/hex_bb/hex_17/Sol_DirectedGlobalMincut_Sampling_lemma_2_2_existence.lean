-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.lemma_2_2_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:07:00.503639+00:00
-- url     : https://prove2.me/submissions/c0b9b1a3-118e-4030-ac73-31f7d13c7b09

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
import Theorems.hex_39.hex_e2.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_existence
import Theorems.hex_fd.hex_3d.Thm_DirectedGlobalMincut_Sampling_two_arborescence_decomposition

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e ≤ (incidence T e + q e) / 2 := by
  obtain ⟨k, c, f, hc0, hc1, hf, hmean⟩ := lemma_3_1_existence G r T hT q hq
  have hcut : ∀ i, ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f i e) := by
    intro i S hS
    have h := (hf i).2 S hS
    unfold cutWeight incidence at h
    have : ((∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f i e) : ℕ) : ℝ) =
        ∑ e ∈ G.enteringArcs S, ((if e ∈ T then (1 : ℝ) else 0) + (f i e : ℝ)) := by
      push_cast [Nat.cast_ite]; rfl
    have h' : (2 : ℝ) ≤ ((∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f i e) : ℕ) : ℝ) := by
      rw [this]; exact h
    exact_mod_cast h'
  have hdec : ∀ i, ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + f i e := fun i =>
    two_arborescence_decomposition G r T hT (f i) (hf i).1 (hcut i)
  choose T₁ T₂ h1 h2 h12 using hdec
  refine ⟨k + k, Fin.append (fun i => c i / 2) (fun i => c i / 2), Fin.append T₁ T₂,
    ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; linarith [hc0 i]
    · simp only [Fin.append_right]; linarith [hc0 i]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← Finset.sum_add_distrib]
    simp_rw [add_halves]
    exact hc1
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact h1 i
    · simp only [Fin.append_right]; exact h2 i
  · intro e
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← Finset.sum_add_distrib]
    have key : ∀ i, c i / 2 * incidence (T₁ i) e + c i / 2 * incidence (T₂ i) e =
        c i / 2 * incidence T e + c i * (f i e : ℝ) / 2 := by
      intro i
      have h := h12 i e
      have h' : incidence (T₁ i) e + incidence (T₂ i) e = incidence T e + (f i e : ℝ) := by
        unfold incidence
        have : (((if e ∈ T₁ i then 1 else 0) + (if e ∈ T₂ i then 1 else 0) : ℕ) : ℝ) =
            (((if e ∈ T then 1 else 0) + f i e : ℕ) : ℝ) := by rw [h]
        push_cast [Nat.cast_ite] at this
        exact this
      linear_combination (c i / 2) * h'
    simp_rw [key]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_div, hc1]
    linarith [hmean e]


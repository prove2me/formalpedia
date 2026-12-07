-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restored_external_seam_cadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:24:45.572555+00:00
-- url     : https://prove2.me/submissions/c13e8f0a-92a4-49e1-ab4d-812053d36607

import Theorems.hex_48.hex_79.Thm_Kyprianou_Ch10_LampertiRepair_cadlag_real_seam_concatenation
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (W lf g lg : ℝ≥0 → ℝ) (C : ℝ≥0∞) (v : ℝ)
    (hWR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt W (Ici t) t)
    (hWL : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
      Tendsto W (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ W t)
    (hLeft : C ≠ ⊤ → Tendsto W (𝓝[<] C.toNNReal) (𝓝 v))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g t)
    (h0 : g 0 = 0) :
    let V (t : ℝ≥0) := if (t : ℝ≥0∞) < C then W t else v + g (t-C.toNNReal)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧
    ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → Tendsto V (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ V t := by
  let V (t : ℝ≥0) := if (t : ℝ≥0∞) < C then W t else v + g (t-C.toNNReal)
  change (∀ t, ContinuousWithinAt V (Ici t) t) ∧
    ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → Tendsto V (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ V t
  by_cases h : C = ⊤
  · have hEq : V = W := by funext t; simp [V,h]
    rw [hEq]
    exact ⟨fun t => hWR t (h.symm ▸ ENNReal.coe_lt_top),
      lf,fun t ht => hWL t ht (h.symm ▸ ENNReal.coe_lt_top)⟩
  · have H := Kyprianou.Ch10.LampertiRepair.cadlag_real_seam_concatenation W g lf lg C.toNNReal v
      (fun t ht => hWR t (by rwa [← ENNReal.coe_toNNReal h,ENNReal.coe_lt_coe]))
      (fun t ht hlt => (hWL t ht (by rwa [← ENNReal.coe_toNNReal h,ENNReal.coe_lt_coe])).1)
      (fun t ht hlt => (hWL t ht (by rwa [← ENNReal.coe_toNNReal h,ENNReal.coe_lt_coe])).2)
      (hLeft h) hG (fun t ht => (hGL t ht).1) (fun t ht => (hGL t ht).2) h0
    have hEq : V = fun t => if t < C.toNNReal then W t else v + g (t-C.toNNReal) := by
      funext t
      have hh : (t : ℝ≥0∞) < C ↔ t < C.toNNReal := by
        nth_rw 1 [← ENNReal.coe_toNNReal h]
        rw [ENNReal.coe_lt_coe]
      simp only [V,hh]
    rw [hEq]
    exact ⟨H.1,fun t => if t < C.toNNReal then lf t else if t = C.toNNReal then v else v + lg (t-C.toNNReal),
      H.2⟩

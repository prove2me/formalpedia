-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.spliced_live_cadlag_and_restoration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:53:47.330554+00:00
-- url     : https://prove2.me/submissions/8b5c6424-f970-4e38-9539-11fa09f05024

import Theorems.hex_48.hex_79.Thm_Kyprianou_Ch10_LampertiRepair_cadlag_real_seam_concatenation
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f g lf lg : ℝ≥0 → ℝ) (W : ℝ≥0 → ℝ)
    (L C : ℝ≥0∞) (Z : Bool)
    (hCL : Z = false → C = L)
    (hF : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → ContinuousWithinAt f (Ici t) t)
    (hFL : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < L →
      Tendsto f (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f t)
    (hFall : Z = true → L ≠ ⊤ → Tendsto f (𝓝[<] L.toNNReal) (𝓝 0))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g t)
    (h0 : g 0 = 0)
    (hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < C →
      W t = if Z = true ∧ L ≤ (t : ℝ≥0∞) then g (t-L.toNNReal) else f t) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt W (Ici t) t) ∧
    ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
      Tendsto W (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ W t := by
  let V (t : ℝ≥0) := if Z = true ∧ L ≤ (t : ℝ≥0∞) then g (t-L.toNNReal) else f t
  have transfer {ℓ : ℝ≥0 → ℝ}
      (hR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt V (Ici t) t)
      (hL : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
        Tendsto V (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ V t) :
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt W (Ici t) t) ∧
      ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
        Tendsto W (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ W t := by
    refine ⟨?_,ℓ,?_⟩
    · intro t ht
      have hN : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, (u : ℝ≥0∞) < C :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht))
      change Tendsto W (𝓝[≥] t) (𝓝 (W t))
      rw [hW t ht]
      exact (hR t ht).tendsto.congr' (hN.mono fun u hu => (hW u hu).symm)
    · intro t ht htC
      have hN : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, (u : ℝ≥0∞) < C :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds htC))
      exact ⟨(hL t ht htC).1.congr' (hN.mono fun u hu => (hW u hu).symm),
        (hW t htC).symm ▸ (hL t ht htC).2⟩
  by_cases hZ : Z = true
  · by_cases hInf : L = ⊤
    · have hEq : V = f := by funext t; simp [V,hInf]
      exact transfer (by rw [hEq]; exact fun t _ => hF t (hInf.symm ▸ ENNReal.coe_lt_top))
        (by rw [hEq]; exact fun t ht _ => hFL t ht (hInf.symm ▸ ENNReal.coe_lt_top))
    · have H := Kyprianou.Ch10.LampertiRepair.cadlag_real_seam_concatenation f g lf lg L.toNNReal 0
        (fun t ht => hF t (by rw [← ENNReal.coe_toNNReal hInf,ENNReal.coe_lt_coe]; exact ht))
        (fun t ht hlt => (hFL t ht (by rw [← ENNReal.coe_toNNReal hInf,ENNReal.coe_lt_coe]; exact hlt)).1)
        (fun t ht hlt => (hFL t ht (by rw [← ENNReal.coe_toNNReal hInf,ENNReal.coe_lt_coe]; exact hlt)).2)
        (hFall hZ hInf) hG (fun t ht => (hGL t ht).1) (fun t ht => (hGL t ht).2) h0
      have hEq : V = fun t => if t < L.toNNReal then f t else (0 : ℝ) + g (t-L.toNNReal) := by
        funext t
        have hI : L ≤ (t : ℝ≥0∞) ↔ L.toNNReal ≤ t := by
          rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hInf]
        by_cases ht : t < L.toNNReal
        · have hh : ¬ L ≤ (t : ℝ≥0∞) := fun h => ht.not_ge (hI.mp h)
          simp [V,hZ,ht,hh]
        · simp [V,hZ,ht,hI.mpr (le_of_not_gt ht)]
      exact transfer (by rw [hEq]; exact fun t _ => H.1 t)
        (by rw [hEq]; exact fun t ht _ => H.2 t ht)
  · have hf : Z = false := Bool.eq_false_iff.mpr hZ
    have hEq : V = f := by funext t; simp [V,hZ]
    exact transfer (by rw [hEq]; exact fun t ht => hF t (hCL hf ▸ ht))
      (by rw [hEq]; exact fun t ht hlt => hFL t ht (hCL hf ▸ hlt))

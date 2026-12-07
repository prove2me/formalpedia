-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.normalized_splice_live_readout
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:20:01.988485+00:00
-- url     : https://prove2.me/submissions/ff1631cd-11d8-4395-92e1-8ab818274a54

import Theorems.hex_ac.hex_56.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_cemetery_ray
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (V : Time → Mass) (X : Time → ℝ)
    (L L₀ ζ : Mass) (Z : Bool)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤)
    (hV0 : 0 < V 0 ∧ V 0 < ⊤) (hX0 : X 0 = 0) (hζ : 0 < ζ) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        if ((t - L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0)
        else ((0,1) : ℝ × ℝ)
      else if V t = ⊤ then (0,1) else ((V t).toReal,0)
    let C := if Z then L + ζ else L
    (Z = false → C = L) ∧ L ≤ C ∧
    (Z = true → L ≠ ⊤ → 0 < L ∧ L < C) ∧ 0 < C ∧
    (∀ t : Time, (t : Mass) < C →
      (W t).1 = if Z = true ∧ L ≤ (t : Mass) then X (t-L.toNNReal) else (V t).toReal) ∧
    (∀ t : Time, (W t).2 ≠ 0 ↔ C ≤ (t : Mass)) ∧
    (∀ t : Time, W t = if (t : Mass) < C then ((W t).1,0) else (0,1)) := by
  let W (t : Time) :=
    if L₀ < (t : Mass) then
      if ((t-L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0) else ((0,1) : ℝ × ℝ)
    else if V t = ⊤ then (0,1) else ((V t).toReal,0)
  let C := if Z then L + ζ else L
  have hL : 0 < L := by
    by_contra! h
    have H := hPost 0 (by simpa using h)
    cases Z
    · exact hV0.2.ne (by simpa using H)
    · exact hV0.1.ne' (by simpa using H)
  have hLC : L ≤ C := by cases Z <;> simp [C]
  obtain ⟨hRay,hCem⟩ := Kyprianou.Ch10.LampertiRepair.actual_spliced_cemetery_ray V X L L₀ ζ Z hCl hPre hPost hζ
  refine ⟨fun h => by simp [C,h],hLC,?_,hL.trans_le hLC,?_,hRay,?_⟩
  · intro h hLtop
    exact ⟨hL,by simp only [C,h,if_true]; exact ENNReal.lt_add_right hLtop hζ.ne'⟩
  · intro t ht
    have hLive : (W t).2 = 0 := by
      by_contra hb
      exact ht.not_ge ((hRay t).mp hb)
    by_cases h : Z = true ∧ L ≤ (t : Mass)
    · rw [if_pos h]
      have h₀ : L₀ = L := by simp [hCl,h.1]
      by_cases hl : L < (t : Mass)
      · change (W t).1 = X (t-L.toNNReal)
        have he : W t = if ((t-L.toNNReal : Time) : Mass) < ζ then (X (t-L.toNNReal),0) else (0,1) := by
          simp only [W,h₀,if_pos hl]
        have hSurv : ((t-L.toNNReal : Time) : Mass) < ζ := by
          by_contra hh
          rw [he,if_neg hh] at hLive
          exact one_ne_zero hLive
        rw [he,if_pos hSurv]
      · have hEq : L = (t : Mass) := le_antisymm h.2 (le_of_not_gt hl)
        have hV : V t = 0 := by simpa [h.1] using hPost t h.2
        simp [W,h₀,hEq,hV,hX0]
    · rw [if_neg h]
      have h₀ : ¬ L₀ < (t : Mass) := by
        intro hl
        rw [hCl] at hl
        split at hl
        · exact h ⟨‹Z = true›,hl.le⟩
        · exact (not_lt_of_ge le_top) hl
      by_cases hv : V t = ⊤ <;> simp [W,h₀,hv]
  · intro t
    by_cases ht : (t : Mass) < C
    · have h2 : (W t).2 = 0 := by
        by_contra hh
        exact ht.not_ge ((hRay t).mp hh)
      rw [if_pos ht]
      exact Prod.ext rfl h2
    · rw [if_neg ht]
      exact hCem t (le_of_not_gt ht)

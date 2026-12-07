-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_absorbing_endpoints_from_clock_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:53.769797+00:00
-- url     : https://prove2.me/submissions/55427c5d-f018-460e-94f1-e66012573a7c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (kill : Ω → Mass) (w : Ω) (s t : Time) :
    let θ (a : Time) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let τ := Levy.firstStrictNegative X.path w
    (∀ a, θ a ≤ τ) →
    (θ s < τ → 0 < X.path (θ s).toNNReal w) →
    (lampertiForward X kill w s = (⊤ : Mass) → lampertiForward X kill w (s+t) = ⊤) ∧
    (lampertiForward X kill w s = 0 → lampertiForward X kill w (s+t) = 0) := by
  let θ (a : Time) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
  let τ := Levy.firstStrictNegative X.path w
  dsimp only
  intro hBound hPos
  have hm : θ s ≤ θ (s+t) := by
    apply sInf_le_sInf
    intro a ha
    exact ⟨ha.1,(ENNReal.coe_le_coe.mpr (show s ≤ s+t from le_self_add)).trans_lt ha.2⟩
  let F (a : Time) : Mass :=
    if kill w ≠ ⊤ ∧ kill w ≤ θ a then ⊤
    else if τ ≠ ⊤ ∧ τ ≤ θ a then 0
    else if θ a = ⊤ then ⊤
    else ENNReal.ofReal (X.path (θ a).toNNReal w)
  change (F s = ⊤ → F (s+t) = ⊤) ∧ (F s = 0 → F (s+t) = 0)
  constructor
  · intro hs
    by_cases hK : kill w ≠ ⊤ ∧ kill w ≤ θ s
    · have hK' : kill w ≠ ⊤ ∧ kill w ≤ θ (s+t) := ⟨hK.1,hK.2.trans hm⟩
      exact if_pos hK'
    · by_cases hτ : τ ≠ ⊤ ∧ τ ≤ θ s
      · simp [F,hK,hτ] at hs
      · by_cases hθ : θ s = ⊤
        · have hτ' : τ = ⊤ := top_unique (hθ ▸ hBound s)
          have hθ' : θ (s+t) = ⊤ := top_unique (hθ ▸ hm)
          by_cases hK' : kill w ≠ ⊤ ∧ kill w ≤ θ (s+t) <;> simp [F,hK',hτ',hθ']
        · exact (ENNReal.ofReal_ne_top
            (by simpa only [F,hK,hτ,hθ,if_false] using hs)).elim
  · intro hs
    by_cases hK : kill w ≠ ⊤ ∧ kill w ≤ θ s
    · simp [F,hK] at hs
    · have hFin : θ s ≠ ⊤ := by
        intro hTop
        have hτ' : τ = ⊤ := top_unique (hTop ▸ hBound s)
        simp [F,hK,hτ',hTop] at hs
      have hEq : θ s = τ := by
        by_contra hNe
        have hh : θ s < τ := lt_of_le_of_ne (hBound s) hNe
        have hτ : ¬ (τ ≠ ⊤ ∧ τ ≤ θ s) := fun H => hh.not_ge H.2
        have hyp := (ENNReal.ofReal_pos.mpr (hPos hh)).ne'
        exact hyp (by simpa only [F,hK,hτ,hFin,if_false] using hs)
      have hNext : θ (s+t) = θ s := (by rw [hEq]; exact hBound (s+t) : θ (s+t) ≤ θ s).antisymm hm
      have hStop : τ ≠ ⊤ ∧ τ ≤ θ (s+t) := ⟨hEq ▸ hFin,by rw [hNext,hEq]⟩
      have hK' : ¬ (kill w ≠ ⊤ ∧ kill w ≤ θ (s+t)) := by rwa [hNext]
      simp only [F,if_neg hK',if_pos hStop]

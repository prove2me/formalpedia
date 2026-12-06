-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.finiteGatedRestartPointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:00.288767+00:00
-- url     : https://prove2.me/submissions/7c5615f7-1e89-4d9b-8a7d-0a8a74050331

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_c8.hex_42.Thm_Kyprianou_Ch09_AppellLane_supResidualGeometry
import Mathlib.Algebra.Order.Hom.Basic
set_option autoImplicit false
open Set
open scoped NNReal

/-- On a finite-horizon path, any inherited suffix is bounded by the full
observed maximum. At the weak passage time it computes its full tested value
on the hitting event, provided the clock does not equal the stop. -/
theorem solution {R : Type*} [Zero R] [Preorder R]
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (f : ℝ≥0 → ℝ) (hf : f 0 = 0)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Iic t))
    (τ : WithTop ℝ≥0) (T : ℝ≥0) (x : ℝ) :
    let t := τ.untopD (0 : ℝ≥0)
    let D := fun s : ℝ≥0 => f (t+s) - f t
    let S := x + G (f,(T : WithTop ℝ≥0))
    let Y := x + f t + G (D,((T : WithTop ℝ≥0)-(t : WithTop ℝ≥0)))
    (∀ g : ℝ → R, (∀ u, 0 ≤ g u) → Monotone g →
      (if τ < (T : WithTop ℝ≥0) then g Y else 0) ≤ g S) ∧
    ∀ (g : ℝ → R) (a : ℝ),
      sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, a - x ≤ f s ∧ v = (s : WithTop ℝ≥0)} = τ →
      (a ≤ S ↔ τ ≤ (T : WithTop ℝ≥0)) → τ ≠ (T : WithTop ℝ≥0) →
      (if τ < (T : WithTop ℝ≥0) then g Y else 0) = (if a ≤ S then g S else 0) := by
  intro t D S Y
  have hY (h : τ < (T : WithTop ℝ≥0)) : Y ≤ S ∧
      ∀ a : ℝ,
        sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, a - x ≤ f s ∧ v = (s : WithTop ℝ≥0)} = τ →
        Y = S := by
    have hn : τ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h.le
    lift τ to ℝ≥0 using hn with u hu
    have ht' : u ≤ T := WithTop.coe_le_coe.mp h.le
    have hgeom := Kyprianou.Ch09.AppellLane.supResidualGeometry G hG f hf hRC hB u T ht'
    have he : ((T : WithTop ℝ≥0) - (u : WithTop ℝ≥0)) = ((T-u : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_sub]
    dsimp only [t,D,Y,S]
    rw [← hu, WithTop.untopD_coe, he, add_assoc]
    refine ⟨?_, fun a hτ => congrArg (fun r : ℝ => x+r) (hgeom.2 _ hτ)⟩
    gcongr
    exact hgeom.1
  constructor
  · intro g h0 hm
    split_ifs with h
    · exact hm (hY h).1
    · exact h0 _
  · intro g a hτ hWeak hTie
    by_cases h : τ < (T : WithTop ℝ≥0)
    · rw [if_pos h, if_pos (hWeak.mpr h.le), (hY h).2 _ hτ]
    · rw [if_neg h, if_neg]
      exact fun hh => h (lt_of_le_of_ne (hWeak.mp hh) hTie)

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.uniqInv_step
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:10.842622+00:00
-- url     : https://prove2.me/submissions/42aec6ee-285d-41e1-ab12-a237bbafd658

import Mathlib
import Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_84.hex_4a.Thm_WeilConjectures_TraceFormula_Model_Cx_lift_step_succ

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.uniqInv_step`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

namespace Cx

universe u v v' v''

variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}

variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

/-- Inductive step of the uniqueness of lifts up to homotopy, descending in degree -/
theorem _root_.solution (hu : IsChain D L u) (hq : IsQIso D L u) {c : ∀ i, P.X i →ₗ[R] D.X i}
    (hcc : IsChain P D c) {t : ∀ i, P.X (i + 1) →ₗ[R] L.X i}
    (ht : ∀ i x, u i (c i x) = hc P L t i x) (k : ℕ) {s : ∀ i, P.X (i + 1) →ₗ[R] D.X i}
    {r : ∀ i, P.X (i + 2) →ₗ[R] L.X i} (hI : UniqInv u c t (k + 1) s r) :
    ∃ s' r', UniqInv u c t k s' r' := by
  obtain ⟨hA, hB, -⟩ := hI
  let G₁ : P.X (k + 1) →ₗ[R] D.X (k + 1) := c (k + 1) - (s (k + 1)).comp (P.d (k + 1))
  let G₂ : P.X (k + 1) →ₗ[R] L.X k := t k + (r k).comp (P.d (k + 1))
  have hG₁ : ∀ y, D.d (k + 1) (G₁ y) = 0 := fun y ↦ by
    simp only [G₁, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [map_sub, ← hcc (k + 1) y, hA (k + 1) le_rfl, P.d_d_apply, map_zero, add_zero, sub_self]
  have hG₂ : ∀ y, u (k + 1) (G₁ y) = L.d k (G₂ y) := fun y ↦ by
    simp only [G₁, G₂, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
    have h1 := ht (k + 1) y
    rw [hc_succ_apply] at h1
    have h2 := hB k le_rfl (P.d (k + 1) y)
    rw [P.d_d_apply, map_zero, sub_zero] at h2
    rw [map_sub, h1, map_add]
    rw [h2]
    abel
  cases k with
  | zero =>
    obtain ⟨h, hh⟩ := lift_step_zero hu hq G₁ G₂ hG₁ hG₂
    refine ⟨Function.update s 0 h, r, fun i hi y ↦ ?_, fun i hi y ↦ ?_, fun _ y ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [Function.update_self, Function.update_of_ne (by omega), (hh y).1]
        simp only [G₁, LinearMap.sub_apply, LinearMap.comp_apply]
        abel
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hA i (by omega) y
    · rw [Function.update_of_ne (by omega)]
      exact hB i (by omega) y
    · rw [Function.update_self, (hh y).2]
      simp only [G₂, LinearMap.add_apply, LinearMap.comp_apply]
      abel
  | succ k =>
    obtain ⟨h₁, h₂, hh⟩ := lift_step_succ hu hq k G₁ G₂ hG₁ hG₂
    refine ⟨Function.update s (k + 1) h₁, Function.update r k h₂, fun i hi y ↦ ?_,
      fun i hi y ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero k)⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · rw [Function.update_self, Function.update_of_ne (by omega), (hh y).1]
        simp only [G₁, LinearMap.sub_apply, LinearMap.comp_apply]
        abel
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hA i (by omega) y
    · rcases Nat.eq_or_lt_of_le hi with hik | hi'
      · obtain rfl : i = k := by omega
        rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
          (hh y).2]
        simp only [G₂, LinearMap.add_apply, LinearMap.comp_apply]
        abel
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hB i (by omega) y

end Cx

end WeilConjectures.TraceFormula.Model
end

end

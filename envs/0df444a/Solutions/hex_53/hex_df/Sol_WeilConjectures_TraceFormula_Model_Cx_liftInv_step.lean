-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.liftInv_step
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:09.955697+00:00
-- url     : https://prove2.me/submissions/9df01bcd-9dbf-4b9a-8da5-ff3a8fe0c308

import Mathlib
import Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_84.hex_4a.Thm_WeilConjectures_TraceFormula_Model_Cx_lift_step_succ

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.liftInv_step`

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

/-- Inductive step of the lift through a quasi-isomorphism, descending in degree -/
theorem _root_.solution (hu : IsChain D L u) (hq : IsQIso D L u) {w : ∀ i, P.X i →ₗ[R] L.X i}
    (hw : IsChain P L w) (k : ℕ) {w' : ∀ i, P.X i →ₗ[R] D.X i}
    {s : ∀ i, P.X (i + 1) →ₗ[R] L.X i} (hI : LiftInv u w (k + 1) w' s) :
    ∃ w'' s', LiftInv u w k w'' s' := by
  obtain ⟨hA, hB, -⟩ := hI

  let G₁ : P.X k →ₗ[R] D.X (k + 1) := (w' (k + 1)).comp (P.d k)
  let G₂ : P.X k →ₗ[R] L.X k := w k - (s k).comp (P.d k)
  have hG₁ : ∀ y, D.d (k + 1) (G₁ y) = 0 := fun y ↦ by
    simp only [G₁, LinearMap.comp_apply]
    rw [hA (k + 1) le_rfl, P.d_d_apply, map_zero]
  have hG₂ : ∀ y, u (k + 1) (G₁ y) = L.d k (G₂ y) := fun y ↦ by
    simp only [G₁, G₂, LinearMap.comp_apply, LinearMap.sub_apply]
    have := hB k le_rfl (P.d k y)
    rw [P.d_d_apply, map_zero, add_zero] at this
    rw [map_sub, ← hw k y, this]
    abel
  cases k with
  | zero =>
    obtain ⟨h, hh⟩ := lift_step_zero hu hq G₁ G₂ hG₁ hG₂
    refine ⟨Function.update w' 0 h, s, fun i hi x ↦ ?_, fun i hi x ↦ ?_, fun _ x ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [Function.update_self, Function.update_of_ne (by omega), (hh x).1]; rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hA i (by omega) x
    · rw [Function.update_of_ne (by omega)]
      exact hB i (by omega) x
    · rw [Function.update_self, (hh x).2]
      simp only [G₂, LinearMap.sub_apply, LinearMap.comp_apply]
      abel
  | succ k =>
    obtain ⟨h₁, h₂, hh⟩ := lift_step_succ hu hq k G₁ G₂ hG₁ hG₂
    refine ⟨Function.update w' (k + 1) h₁, Function.update s k h₂, fun i hi x ↦ ?_,
      fun i hi x ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero k)⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · rw [Function.update_self, Function.update_of_ne (by omega), (hh x).1]; rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hA i (by omega) x
    · rcases Nat.eq_or_lt_of_le hi with hik | hi'
      · obtain rfl : i = k := by omega
        rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
          (hh x).2]
        simp only [G₂, LinearMap.sub_apply, LinearMap.comp_apply]
        abel
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hB i (by omega) x

end Cx

end WeilConjectures.TraceFormula.Model
end

end

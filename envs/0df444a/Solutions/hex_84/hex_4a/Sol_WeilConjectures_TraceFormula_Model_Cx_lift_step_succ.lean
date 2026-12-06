-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.lift_step_succ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:08.673814+00:00
-- url     : https://prove2.me/submissions/d0661c1e-89d5-443f-bd0e-246a3523c2e2

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.lift_step_succ`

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

/-- One degree of lifting through a quasi-isomorphism from a projective module -/
theorem _root_.solution (hu : IsChain D L u) (hq : IsQIso D L u) (i : ℕ) {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Projective R M] (G₁ : M →ₗ[R] D.X (i + 2))
    (G₂ : M →ₗ[R] L.X (i + 1)) (hG₁ : ∀ y, D.d (i + 2) (G₁ y) = 0)
    (hG₂ : ∀ y, u (i + 2) (G₁ y) = L.d (i + 1) (G₂ y)) :
    ∃ (h₁ : M →ₗ[R] D.X (i + 1)) (h₂ : M →ₗ[R] L.X i),
      ∀ y, D.d (i + 1) (h₁ y) = G₁ y ∧ u (i + 1) (h₁ y) + L.d i (h₂ y) = G₂ y := by
  let π : D.X (i + 1) × L.X i →ₗ[R] D.X (i + 2) × L.X (i + 1) :=
    ((D.d (i + 1)).comp (LinearMap.fst R _ _)).prod
      ((u (i + 1)).comp (LinearMap.fst R _ _) + (L.d i).comp (LinearMap.snd R _ _))
  have hmem : ∀ y, (G₁.prod G₂) y ∈ LinearMap.range π := fun y ↦ by
    obtain ⟨a', b', h1, h2⟩ := hq.acyc_succ hu i (G₁ y) (G₂ y) (hG₁ y) (hG₂ y)
    exact ⟨(a', b'), Prod.ext h1 h2⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π.rangeRestrict
    ((G₁.prod G₂).codRestrict _ hmem) (LinearMap.surjective_rangeRestrict π)
  refine ⟨(LinearMap.fst R _ _).comp h, (LinearMap.snd R _ _).comp h, fun y ↦ ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hh y)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

end Cx

end WeilConjectures.TraceFormula.Model
end

end

-- Prove2me | solution 1 for WeilConjectures.CurveTrace.GroupAlgebra.exists_finite_injective_summand
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:40.110144+00:00
-- url     : https://prove2.me/submissions/4346c7de-b080-461f-a358-2fa491972380

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
import Theorems.hex_df.hex_30.Thm_WeilConjectures_CurveTrace_FiniteEnvelope_finite_injective_extension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.GroupAlgebra.exists_finite_injective_summand`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.GroupAlgebra

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (I : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) [CategoryTheory.Injective I]
  (S : Submodule (MonoidAlgebra (ZMod n) G) I) [Finite S]

/-- Finite submodules of injective group-ring modules lie in finite injective ones -/
theorem _root_.solution :
    ∃ (T : Submodule (MonoidAlgebra (ZMod n) G) I), S ≤ T ∧
      Finite T ∧ Module.Injective (MonoidAlgebra (ZMod n) G) T := by
  let A := MonoidAlgebra (ZMod n) G
  let : Small.{0} S := inferInstance
  let : Finite (Shrink.{0} S) := Finite.of_equiv S (equivShrink S)
  let S₀ := ModuleCat.of A (Shrink.{0} S)
  let E := coefficientDual n G S₀ → A
  let i : S₀ →ₗ[A] E := regularEvaluation n G S₀
  have hi : Function.Injective i := regularEvaluation_injective n G S₀
  let : CategoryTheory.Injective (ModuleCat.of A A) := zmod_groupAlgebra_injective G n
  let : Module.Injective A A := Module.injective_module_of_injective_object A A
  let : Module.Injective A E := inferInstance
  let : Module.Injective A I := Module.injective_module_of_injective_object A I
  let j : S₀ →ₗ[A] I := S.subtype.comp (Shrink.linearEquiv A S).toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp (Shrink.linearEquiv A S).injective
  obtain ⟨T, hT, g, hg, a, ha⟩ := FiniteEnvelope.finite_injective_extension i hi j hj
  let : Module.Injective A T := hT
  let : Finite g.range := Finite.of_surjective g.rangeRestrict (by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩)
  have hS : S ≤ g.range := by
    intro x hx
    obtain ⟨y, hy⟩ := (Shrink.linearEquiv A S).surjective ⟨x, hx⟩
    refine ⟨a y, ?_⟩
    have h := DFunLike.congr_fun ha y
    change g (a y) = j y at h
    change g (a y) = x
    rw [h]
    exact congrArg Subtype.val hy
  exact ⟨g.range, hS, inferInstance,
    Module.Injective.of_ringEquiv (RingEquiv.refl A) (LinearEquiv.ofInjective g hg)⟩

end WeilConjectures.CurveTrace.GroupAlgebra
end

end

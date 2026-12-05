-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNCd.VanGood.of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:13:27.532213+00:00
-- url     : https://prove2.me/submissions/14053a7e-5a90-4a1c-b488-3a620d4638c0

import Mathlib
import Definitions.hex_80.hex_88.Def_WeilConjectures_TraceFormula_CorollaryPNCdLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNCd.VanGood.of_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Triang

variable {𝒞 : Type*} [Category* 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] (V : 𝒞)

variable {V}

end Triang

section Bounded

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (D : ℤ) (P : ℤ → 𝒜 → Prop)

open VanGood in

/-- The vanishing property holds for bounded complexes when it holds for their cohomology objects -/
theorem _root_.solution (hPi : ∀ {A B : 𝒜} (n : ℤ), (A ≅ B) → P n A → P n B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P n A → VanGood V D ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P i ((homologyFunctor 𝒜 i).obj X)) → VanGood V D X := by
  intro d
  induction d with
  | zero =>
    intro X a h₁ h₂ hX
    have : X.IsLE a := by simpa using h₂
    exact VanGood.of_single V D P hPi hP X a (hX a le_rfl (by simp))
  | succ d ih =>
    intro X a h₁ h₂ hX
    let T := ((TStructure.t (C := 𝒜)).triangleLEGE a (a + 1) rfl).obj X
    have hT : T ∈ distTriang _ :=
      (TStructure.t (C := 𝒜)).triangleLEGE_distinguished a (a + 1) rfl X
    have hz₃ : ∀ i, i < a + 1 → Limits.IsZero ((homologyFunctor 𝒜 i).obj T.obj₃) := fun i hi ↦ by
      have : T.obj₃.IsGE (a + 1) := by
        show (TStructure.t (C := 𝒜)).IsGE ((TStructure.t.truncGE (a + 1)).obj X) (a + 1)
        infer_instance
      exact DerivedCategory.isZero_of_isGE T.obj₃ (a + 1) i hi
    have hz₁ : ∀ i, a < i → Limits.IsZero ((homologyFunctor 𝒜 i).obj T.obj₁) := fun i hi ↦ by
      have : T.obj₁.IsLE a := by
        show (TStructure.t (C := 𝒜)).IsLE ((TStructure.t.truncLE a).obj X) a
        infer_instance
      exact DerivedCategory.isZero_of_isLE T.obj₁ a i hi
    have g₁ : VanGood V D T.obj₁ := by
      have : T.obj₁.IsGE a := by
        show (TStructure.t (C := 𝒜)).IsGE ((TStructure.t.truncLE a).obj X) a
        infer_instance
      have : T.obj₁.IsLE a := by
        show (TStructure.t (C := 𝒜)).IsLE ((TStructure.t.truncLE a).obj X) a
        infer_instance
      have hm : Mono ((homologyFunctor 𝒜 a).map T.mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff T hT (a - 1) a (by omega)).2
          ((hz₃ (a - 1) (by omega)).eq_of_src _ _)
      have he : Epi ((homologyFunctor 𝒜 a).map T.mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff T hT a).2 ((hz₃ a (by omega)).eq_of_tgt _ _)
      have : IsIso ((homologyFunctor 𝒜 a).map T.mor₁) := isIso_of_mono_of_epi _
      exact VanGood.of_single V D P hPi hP T.obj₁ a
        (hPi a (asIso ((homologyFunctor 𝒜 a).map T.mor₁)).symm (hX a le_rfl (by omega)))
    have g₃ : VanGood V D T.obj₃ := by
      have : T.obj₃.IsGE (a + 1) := by
        show (TStructure.t (C := 𝒜)).IsGE ((TStructure.t.truncGE (a + 1)).obj X) (a + 1)
        infer_instance
      have : X.IsLE (a + 1 + d) := by
        have h : a + ((d + 1 : ℕ) : ℤ) = a + 1 + d := by omega
        rw [← h]; exact h₂
      have : T.obj₃.IsLE (a + 1 + d) := by
        show (TStructure.t (C := 𝒜)).IsLE ((TStructure.t.truncGE (a + 1)).obj X) (a + 1 + d)
        infer_instance
      refine ih T.obj₃ (a + 1) inferInstance this fun i hi hi' ↦ ?_
      have hm : Mono ((homologyFunctor 𝒜 i).map T.mor₂) :=
        (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2 ((hz₁ i (by omega)).eq_of_src _ _)
      have he : Epi ((homologyFunctor 𝒜 i).map T.mor₂) :=
        (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
          ((hz₁ (i + 1) (by omega)).eq_of_tgt _ _)
      have : IsIso ((homologyFunctor 𝒜 i).map T.mor₂) := isIso_of_mono_of_epi _
      exact hPi i (asIso ((homologyFunctor 𝒜 i).map T.mor₂)) (hX i (by omega) (by omega))
    exact VanGood.of_triangle T hT g₁ g₃

end Bounded

end WeilConjectures.TraceFormula.ModEll.PNCd
end

end

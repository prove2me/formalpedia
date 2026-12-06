-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.FinGood.of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:08.897666+00:00
-- url     : https://prove2.me/submissions/bd991474-07f4-4459-8499-29e3cd1419e3

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.FinGood.of_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.ModEll

section Triang

variable {𝒞 : Type*} [Category* 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] (V : 𝒞)

variable {V}

end Triang

section Bounded

open DerivedCategory

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

/-- A property of bounded complexes in the derived category deduced from their cohomology objects -/
theorem _root_.solution (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → FinGood V ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P ((homologyFunctor 𝒜 i).obj X)) → FinGood V X := by
  intro d
  induction d with
  | zero =>
    intro X a h₁ h₂ hX
    have : X.IsLE a := by simpa using h₂
    exact FinGood.of_single V P hPi hP X a (hX a le_rfl (by simp))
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
    have g₁ : FinGood V T.obj₁ := by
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
      exact FinGood.of_single V P hPi hP T.obj₁ a
        (hPi (asIso ((homologyFunctor 𝒜 a).map T.mor₁)).symm (hX a le_rfl (by omega)))
    have g₃ : FinGood V T.obj₃ := by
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
      exact hPi (asIso ((homologyFunctor 𝒜 i).map T.mor₂)) (hX i (by omega) (by omega))
    exact FinGood.of_triangle T hT g₁ g₃

end Bounded

end WeilConjectures.TraceFormula.ModEll

end

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.PhiGood.of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:23.843038+00:00
-- url     : https://prove2.me/submissions/e4251b13-7fac-47d3-9883-2834a48a6a3c

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Theorems.hex_f9.hex_45.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_triangle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.PhiGood.of_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Good

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated] (V : 𝒞)

variable {Φ V}

end Good

section Bounded

open DerivedCategory

variable {𝒜 𝒟 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* 𝒟]
  [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟] (Φ : DerivedCategory 𝒜 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

/-- A good property on bounded complexes -/
theorem _root_.solution (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → ΦGood Φ V ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P ((homologyFunctor 𝒜 i).obj X)) → ΦGood Φ V X := by
  intro d
  induction d with
  | zero =>
    intro X a h₁ h₂ hX
    have : X.IsLE a := by simpa using h₂
    exact ΦGood.of_single Φ V P hPi hP X a (hX a le_rfl (by simp))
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

    have g₁ : ΦGood Φ V T.obj₁ := by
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
      exact ΦGood.of_single Φ V P hPi hP T.obj₁ a
        (hPi (asIso ((homologyFunctor 𝒜 a).map T.mor₁)).symm (hX a le_rfl (by omega)))

    have g₃ : ΦGood Φ V T.obj₃ := by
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
    exact WeilConjectures.TraceFormula.Proj.PhiGood.of_triangle T hT g₁ g₃

end Bounded

end WeilConjectures.TraceFormula.Proj

end

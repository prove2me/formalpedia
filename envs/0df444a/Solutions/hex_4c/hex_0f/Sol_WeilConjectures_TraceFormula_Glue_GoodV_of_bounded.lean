-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.GoodV.of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:09.623249+00:00
-- url     : https://prove2.me/submissions/8ff73bb5-fc34-4cb2-a241-26f4192d26f6

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.GoodV.of_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Ab

variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)

variable {g iZ}

open GoodV in

/-- Vanishing over a closed subset for bounded complexes -/
theorem _root_.solution (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) :
    ∀ (d : ℕ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (a : ℤ), K.IsGE a →
      K.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) →
      GoodV g iZ K := by
  intro d
  induction d with
  | zero =>
    intro K a h₁ h₂ hK
    have : K.IsLE a := by simpa using h₂
    exact GoodV.of_single h0 K a (hK a le_rfl (by simp))
  | succ d ih =>
    intro K a h₁ h₂ hK
    let t := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf X)
    let T := (t.triangleLEGE a (a + 1) rfl).obj K
    have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished a (a + 1) rfl K
    let T' := DerivedCategory.Plus.ι.mapTriangle.obj T
    have hT' : T' ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished T hT
    have i₃ : T.obj₃.IsGE (a + 1) := by
      show t.IsGE ((t.truncGE (a + 1)).obj K) (a + 1)
      infer_instance
    have i₁ : T.obj₁.IsLE a := by
      show t.IsLE ((t.truncLE a).obj K) a
      infer_instance
    have i₁' : T.obj₁.IsGE a := by
      show t.IsGE ((t.truncLE a).obj K) a
      infer_instance
    have hz₃ : ∀ i, i < a + 1 → IsZero ((DerivedCategory.homologyFunctor _ i).obj T'.obj₃) :=
      fun i hi ↦ DerivedCategory.isZero_of_isGE (DerivedCategory.Plus.ι.obj T.obj₃) (a + 1) i hi
    have hz₁ : ∀ i, a < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj T'.obj₁) :=
      fun i hi ↦ DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj T.obj₁) a i hi
    have g₁ : GoodV g iZ T.obj₁ := by
      have hm : Mono ((DerivedCategory.homologyFunctor _ a).map T'.mor₁) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' (a - 1) a
          (by omega)).2 ((hz₃ (a - 1) (by omega)).eq_of_src _ _)
      have he : Epi ((DerivedCategory.homologyFunctor _ a).map T'.mor₁) :=
        (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T' hT' a).2
          ((hz₃ a (by omega)).eq_of_tgt _ _)
      have : IsIso ((DerivedCategory.homologyFunctor _ a).map T'.mor₁) := isIso_of_mono_of_epi _
      exact GoodV.of_single h0 T.obj₁ a
        (VanishOver.of_iso (asIso ((DerivedCategory.homologyFunctor _ a).map T'.mor₁)).symm
          (hK a le_rfl (by omega)))
    have g₃ : GoodV g iZ T.obj₃ := by
      have : K.IsLE (a + 1 + d) := by
        have h : a + ((d + 1 : ℕ) : ℤ) = a + 1 + d := by omega
        rw [← h]; exact h₂
      have : T.obj₃.IsLE (a + 1 + d) := by
        show t.IsLE ((t.truncGE (a + 1)).obj K) (a + 1 + d)
        infer_instance
      refine ih T.obj₃ (a + 1) inferInstance this fun i hi hi' ↦ ?_
      have hm : Mono ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T' hT' i).2
          ((hz₁ i (by omega)).eq_of_src _ _)
      have he : Epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
        (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T' hT' i (i + 1) rfl).2
          ((hz₁ (i + 1) (by omega)).eq_of_tgt _ _)
      have : IsIso ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) := isIso_of_mono_of_epi _
      exact VanishOver.of_iso (asIso ((DerivedCategory.homologyFunctor _ i).map T'.mor₂))
        (hK i (by omega) (by omega))
    exact GoodV.of_triangle T hT g₁ g₃

end Ab

end WeilConjectures.TraceFormula.Glue
end

end

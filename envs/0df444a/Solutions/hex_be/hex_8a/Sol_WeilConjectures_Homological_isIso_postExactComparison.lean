-- Prove2me | solution 1 for WeilConjectures.Homological.isIso_postExactComparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:25.241619+00:00
-- url     : https://prove2.me/submissions/42c68e48-a60e-47d0-9dbe-1ef90818929d

import Mathlib
import Theorems.hex_d5.hex_8a.Thm_WeilConjectures_Homological_postExactComparison_fac
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.isIso_postExactComparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


namespace WeilConjectures.Homological

section Comparison

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

/-- $R(L\circ P)\cong L^+\circ RP$ for an exact $L$ -/
theorem _root_.solution : IsIso (postExactComparison P L) := by
  have h (K : DerivedCategory.Plus A) : IsIso ((postExactComparison P L).app K) := by
    obtain ⟨I, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙
        (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)) K
    rw [← NatTrans.isIso_app_iff_of_iso (postExactComparison P L) e]
    let J := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
    change IsIso ((postExactComparison P L).app (DerivedCategory.Plus.Qh.obj J))
    have h1 : IsIso ((P ⋙ L).rightDerivedFunctorPlusUnit.app J) := by infer_instance
    have h2 : IsIso (P.rightDerivedFunctorPlusUnit.app J) := by infer_instance
    have h3 : IsIso ((P ⋙ L).rightDerivedFunctorPlusUnit.app J ≫
        (postExactComparison P L).app (DerivedCategory.Plus.Qh.obj J)) := by
      rw [postExactComparison_fac]
      infer_instance
    exact IsIso.of_isIso_comp_left ((P ⋙ L).rightDerivedFunctorPlusUnit.app J) _
  exact NatIso.isIso_of_isIso_app _

end Comparison

section BaseChange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

end BaseChange

end WeilConjectures.Homological
end

end

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.exists_forget_rightDerived_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:40.713549+00:00
-- url     : https://prove2.me/submissions/6e4e2e34-9140-4259-9c54-9f18823227e0

import Mathlib
import Definitions.hex_35.hex_b0.Def_WeilConjectures_TraceFormula_GlueCtfLineCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.exists_forget_rightDerived_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite
open CategoryTheory.Abelian
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Compare

variable (n : ℕ) [NeZero n] {X Y : Scheme.{0}} (f : Y ⟶ X)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Derived pushforward forgets coefficients -/
theorem _root_.solution (M : DerivedCategory.Plus (Sheaves Y n)) :
    ∃ M' : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y),
      Nonempty (DerivedCategory.Plus.ι.obj M' ≅
        (forgetFunctor Y n).mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj M)) ∧
      Nonempty ((forgetFunctor X n).mapDerivedCategory.obj
          (DerivedCategory.Plus.ι.obj ((RΛ n f).obj M)) ≅
        DerivedCategory.Plus.ι.obj ((Proj.derivedPush f).obj M')) := by
  obtain ⟨a, ha⟩ := M.2
  have : M.IsGE a := (M.isGE_ι_obj_iff a).1 ha
  obtain ⟨L, _, ⟨eM⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso M a
  let L' := (InjectiveObject.ι _).mapCochainComplexPlus.obj L
  have hL : ∀ q, Injective (L'.obj.X q) := fun q ↦ (L.obj.X q).2
  refine ⟨DerivedCategory.Plus.Q.obj (forgetPlus n L'), ⟨?_⟩, ⟨?_⟩⟩
  · exact Proj.plusQIso (forgetPlus n L') ≪≫
      ((forgetFunctor Y n).mapDerivedCategoryFactors.app L'.obj).symm ≪≫
      (forgetFunctor Y n).mapDerivedCategory.mapIso
        ((Proj.plusQIso L').symm ≪≫ DerivedCategory.Plus.ι.mapIso eM)
  · exact (forgetFunctor X n).mapDerivedCategory.mapIso
        (DerivedCategory.Plus.ι.mapIso ((RΛ n f).mapIso eM.symm)) ≪≫
      forgetRightDerivedInjIso n f L' hL

end Compare

end WeilConjectures.TraceFormula.Glue
end

end

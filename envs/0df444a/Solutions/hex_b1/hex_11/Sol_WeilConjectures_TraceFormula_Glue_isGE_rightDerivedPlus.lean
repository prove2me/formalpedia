-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:49.385165+00:00
-- url     : https://prove2.me/submissions/8c18cd41-a56a-4243-9410-9c69d2e7ef20

import Mathlib
import Definitions.hex_03.hex_2a.Def_WeilConjectures_TraceFormula_GlueCtfLineTorPrelude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.pointSheafFiber_additive

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite
open WeilConjectures.Etale
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) [NeZero n]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Right derived functors preserve lower bounds -/
theorem _root_.solution {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (K : DerivedCategory.Plus C) (a : ℤ) [K.IsGE a] : (F.rightDerivedFunctorPlus.obj K).IsGE a := by
  obtain ⟨L, _, ⟨eM⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K a
  let L' := (InjectiveObject.ι _).mapCochainComplexPlus.obj L
  have hL : ∀ q, Injective (L'.obj.X q) := fun q ↦ (L.obj.X q).2
  have : L'.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex _).obj L.obj) a
    infer_instance
  have : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L'.obj)).IsGE a :=
    inferInstance
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso eM.symm) ≪≫
      Proj.injComplexIso F L' hL).symm) a

end WeilConjectures.TraceFormula.Glue
end

end

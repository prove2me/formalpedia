-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:28.279405+00:00
-- url     : https://prove2.me/submissions/17153af6-5d3a-44ce-8c07-565e4094b66b

import Mathlib
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Base change on stalks from the fibre comparison -/
theorem _root_.solution
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (q : ℕ) (G : SmallEtaleAbelianSheaf X)
    (hPhi : Function.Bijective (PhiBC H s q G)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}).map
      (higherDirectImageBaseChange H q G)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hχ : Function.Bijective ((sheafFiberPullbackIso π s).hom.app
      ((higherDirectImage g q).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s).sheafFiber.map
      (higherDirectImageBaseChange H q G)
        ((sheafFiberPullbackIso π s).hom.app ((higherDirectImage g q).obj G) z)) =
      (stalkEquiv s g' q ((smallEtalePullback π').obj G)).symm ∘
        PhiBC H s q G ∘ stalkEquiv (s ≫ π) g q G := by
    funext z
    apply (stalkEquiv s g' q ((smallEtalePullback π').obj G)).injective
    rw [stalk_baseChange H s q G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s).sheafFiber.map
      (higherDirectImageBaseChange H q G)
        ((sheafFiberPullbackIso π s).hom.app ((higherDirectImage g q).obj G) z)) := by
    rw [hc]
    exact (stalkEquiv s g' q _).symm.bijective.comp
      (hPhi.comp (stalkEquiv (s ≫ π) g q G).bijective)
  exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s).sheafFiber.map
    (higherDirectImageBaseChange H q G) y) hχ).1 hb

end WeilConjectures.TraceFormula.Glue
end

end

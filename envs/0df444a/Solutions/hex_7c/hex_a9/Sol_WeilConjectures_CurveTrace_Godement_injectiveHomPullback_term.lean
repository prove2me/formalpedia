-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.injectiveHomPullback_term
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:36.297686+00:00
-- url     : https://prove2.me/submissions/a33a448e-6330-4194-b4f2-5066c1c020e4

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.injectiveHomPullback_term`

The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

/-- **Pullback of Hom cochains, termwise** (Stacks 06XR): the pullback of a cochain `z` from `ℤ_Y[0]` to the injective
resolution of `A` is `ℤ_X ≅ f^* ℤ_Y`, then `f^* z`, then the coefficient comparison map. -/
theorem _root_.solution (q : ℤ)
    (z : Cochain ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj (integralSheaf Y))
      (CompactSupportModel.resolution A).cochainComplex q) :
    ((injectiveHomPullback f A).f q).hom z =
      Cochain.fromSingleMk
        ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
          (smallEtalePullback f).map ((Cochain.fromSingleEquiv (zero_add q)) z) ≫
          (injectivePullbackCoefficientMap f A).f q) (zero_add q) := by
  apply (Cochain.fromSingleEquiv (zero_add q)).injective
  simp [injectiveHomPullback, injectiveSectionsPullback, mapComplexComp_refl_inv,
    CompactSupportModel.homSingleIso]
  let e : Cochain ((singleFunctor (SmallEtaleAbelianSheaf X) 0).obj (integralSheaf X))
        (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex q ≃+
      (integralSheaf X ⟶ (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex.X q) :=
    Cochain.fromSingleEquiv (zero_add q)
  change e (e.symm (((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
      (smallEtalePullback f).map ((Cochain.fromSingleEquiv (zero_add q)) z)) ≫
        (injectivePullbackCoefficientMap f A).f q)) = _
  rw [e.apply_symm_apply]
  exact Category.assoc _ _ _

end WeilConjectures.CurveTrace.Godement

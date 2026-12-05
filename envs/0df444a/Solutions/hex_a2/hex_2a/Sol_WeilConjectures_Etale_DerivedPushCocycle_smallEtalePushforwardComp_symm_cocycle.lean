-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.smallEtalePushforwardComp_symm_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:25.086027+00:00
-- url     : https://prove2.me/submissions/58f12808-2de5-4cea-871a-d1488f672c64

import Mathlib
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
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
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.smallEtalePushforwardComp_symm_cocycle`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

section Schemes

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.CurveTrace.Trace.IteratedBaseChange (smallEtalePushforwardComp_assoc)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Cocycle condition for the composition isomorphisms of étale pushforwards -/
theorem _root_.solution {X Y Z W : Scheme.{0}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) :
    (smallEtalePushforwardComp (r ≫ q) p).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePushforwardComp r q).symm (smallEtalePushforward p) =
      eqToIso (congrArg smallEtalePushforward (Category.assoc r q p)) ≪≫
        (smallEtalePushforwardComp r (q ≫ p)).symm ≪≫
          Functor.isoWhiskerLeft (smallEtalePushforward r) (smallEtalePushforwardComp q p).symm := by
  have H := congrArg Iso.inv (smallEtalePushforwardComp_assoc r q p)
  simp only [Iso.trans_inv, eqToIso.inv, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Category.assoc] at H
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  rw [← cancel_epi (eqToHom (congrArg smallEtalePushforward (Category.assoc r q p)).symm), H,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine NatTrans.ext (funext fun K ↦ ?_)
  simp

end Schemes

end WeilConjectures.Etale.DerivedPushCocycle
end

end

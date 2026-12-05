-- Prove2me | solution 1 for WeilConjectures.Etale.pullbackComp_right_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:16.561776+00:00
-- url     : https://prove2.me/submissions/1d2db295-7922-41ec-89d5-345541f1cee1

import Mathlib
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_04.hex_51.Thm_WeilConjectures_Etale_pushforwardComp_right_id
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
# Solution of `WeilConjectures.Etale.pullbackComp_right_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Glue (pullbackComp_conj_hom eqToHom_conj)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

section Faisceaux

variable {X Y X' : Scheme.{0}}

/-- The composition isomorphism of pullbacks with an identity -/
theorem _root_.solution (f : X ⟶ Y) :
    eqToHom (congrArg (fun a : X ⟶ Y ↦ PB a) (Category.comp_id f).symm) ≫
        (smallEtalePullbackComp f (𝟙 Y)).hom =
      (Functor.isoWhiskerRight (smallEtalePullbackId Y) (PB f) ≪≫ Functor.leftUnitor (PB f)).inv := by
  let e := Functor.isoWhiskerLeft (PF f) (smallEtalePushforwardId Y) ≪≫ Functor.rightUnitor (PF f)
  have he : Adjunction.leftAdjointCompIso (adj (𝟙 Y)) (adj f) (adj f) e =
      Functor.isoWhiskerRight (smallEtalePullbackId Y) (PB f) ≪≫ Functor.leftUnitor (PB f) :=
    Adjunction.leftAdjointCompIso_id_comp (adj (𝟙 Y)) (adj f) e (smallEtalePushforwardId Y) rfl
  rw [← he]
  apply (conjugateEquiv ((adj (𝟙 Y)).comp (adj f)) (adj f)).injective
  rw [← conjugateEquiv_comp _ (adj (f ≫ 𝟙 Y)) _, pullbackComp_conj_hom,
    eqToHom_conj (Category.comp_id f).symm, Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  exact pushforwardComp_right_id f

end Faisceaux

end WeilConjectures.Etale
end

end

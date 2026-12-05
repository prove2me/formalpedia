-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.isFinite_fromNormalization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:09.532932+00:00
-- url     : https://prove2.me/submissions/311b2809-d39b-4153-9f5d-0a3b452d89d1

import Mathlib
import Theorems.hex_df.hex_45.Thm_WeilConjectures_Etale_CurveCd_finite_integralClosure_sections_prime
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.isFinite_fromNormalization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

/-- The relative normalization of a reduced scheme of finite type over a field is finite -/
theorem _root_.solution (k : Type) [Field k] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X] [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiSeparated f] : IsFinite f.fromNormalization := by
  rw [isFinite_iff]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  rw [Scheme.Hom.fromNormalization_app f hU, CommRingCat.hom_comp]
  refine RingHom.Finite.comp ?_ ?_
  · exact RingHom.Finite.of_surjective _
      (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.surjective
  · let _ := (f.app U).hom.toAlgebra
    rw [CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime k g f hU

end WeilConjectures.Etale.CurveCd
end

end

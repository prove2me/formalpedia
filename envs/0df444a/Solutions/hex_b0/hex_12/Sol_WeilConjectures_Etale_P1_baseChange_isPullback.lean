-- Prove2me | solution 1 for WeilConjectures.Etale.P1_baseChange_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:52.365349+00:00
-- url     : https://prove2.me/submissions/0f831cbe-66b6-455a-9004-bea59607ddfa

import Mathlib
import Definitions.hex_80.hex_95.Def_WeilConjectures_ProjectiveLineHeavy
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.P1_baseChange_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine

namespace WeilConjectures.Etale

/-- The projective line and its affine chart under base change -/
theorem _root_.solution {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') :
    ∃ g' : P1 B' ⟶ P1 B,
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (P1.ιU B') (P1.ιU B) g' ∧
      IsPullback g' (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra B B' := φ.toAlgebra
  letI : Algebra (Polynomial B) (Polynomial B') := Polynomial.algebra B B'
  have hR : IsPullback (P1.bcMap B B') (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φ)) :=
    P1.isPullback_bcMap B B'
  refine ⟨P1.bcMap B B', ?_, hR⟩
  have hc : Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ P1.ιU B =
      P1.ιU B' ≫ P1.bcMap B B' := (P1.ιU_bcMap B B').symm
  have hout : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
      (P1.ιU B' ≫ P1.π B') (P1.ιU B ≫ P1.π B) (Spec.map (CommRingCat.ofHom φ)) := by
    rw [P1.ιU_π, P1.ιU_π]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout B B' (Polynomial B) (Polynomial B'))).flip
  exact IsPullback.of_bot hout hc hR

end WeilConjectures.Etale
end

end

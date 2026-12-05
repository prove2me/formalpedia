-- Prove2me | solution 1 for WeilConjectures.Etale.genArrow_eSec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:00.569329+00:00
-- url     : https://prove2.me/submissions/94d958de-3ab6-494b-b80b-f9df58dcd7c9

import Mathlib
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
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
# Solution of `WeilConjectures.Etale.genArrow_eSec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale

universe u

variable {X : Scheme.{u}}

/-- Value of a generator map on the canonical section -/
theorem _root_.solution {Q R : X.Etale} (f : Q ⟶ R) (N : ℕ) :
    (genArrow f N).hom.app (op Q) (eSec Q N) = (genSheaf R N).obj.map f.op (eSec R N) :=
  gen_app_eSec _ _

end WeilConjectures.Etale
end

end

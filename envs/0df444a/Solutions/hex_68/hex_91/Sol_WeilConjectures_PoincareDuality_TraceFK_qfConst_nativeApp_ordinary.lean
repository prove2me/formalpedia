-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_ordinary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:15.935284+00:00
-- url     : https://prove2.me/submissions/48616b6b-17c4-4edc-b359-92d293f7c18a

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Theorems.hex_07.hex_c9.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_ordinary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The constant trace of a finite model, read on the ordinary pushforward -/
theorem _root_.solution
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (A : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app A =
      (higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (qfTrace (openFiniteModel j p)).app (const Y A) := by
  exact qfTraceConst_app (openFiniteModel j p) A

end WeilConjectures.PoincareDuality.TraceFK
end

end

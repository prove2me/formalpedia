-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:12.921736+00:00
-- url     : https://prove2.me/submissions/86cd36e5-2bdb-497e-8609-9c0faeb1f714

import Mathlib
import Theorems.hex_fc.hex_c3.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Pulled-back reading of the constant trace, with the output coefficient -/
theorem _root_.solution
    {U P Y T : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullback v).map ((qfTraceConst (openFiniteModel j p)).app A) ≫
        (constIso v A).hom =
      (smallEtalePullback v).map
        ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
          (qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom := by
  exact congrArg (fun f ↦ f ≫ (constIso v A).hom)
    (qfConst_nativeApp_pullback j p v A)

end WeilConjectures.PoincareDuality.TraceFK
end

end

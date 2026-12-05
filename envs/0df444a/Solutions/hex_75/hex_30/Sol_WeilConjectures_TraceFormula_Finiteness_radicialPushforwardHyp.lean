-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:29:02.689969+00:00
-- url     : https://prove2.me/submissions/8acc609f-c38c-4d91-8a01-42016f8a945c

import Mathlib
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Radicial pushforward preserves finite locally constant sheaves -/
theorem _root_.solution : RadicialPushforwardHyp.{0} :=
  fun _ _ β hβ G hG ↦ isFiniteLocallyConstant_pushforward_of_isPurelyInsepFactor β hβ
    (etaleLocalLiftHyp_of_isPurelyInsepFactor β hβ) G hG

end WeilConjectures.TraceFormula.Finiteness
end

end

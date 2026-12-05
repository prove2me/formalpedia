-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekZero_iso_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:33:09.024718+00:00
-- url     : https://prove2.me/submissions/d88ed2e1-23cc-4281-9e98-4d46384f56e7

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekZero_iso_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- $R^0$ of a model of an isomorphism is the pullback -/
theorem _root_.solution {X P Y : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [IsProper p] (e : Y ≅ X) (h : j ≫ p = e.inv) :
    Nonempty (RfShriek.higher j p 0 ≅ smallEtalePullback e.hom) := by
  haveI : IsClosedImmersion (j ≫ p) := by rw [h]; infer_instance
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp j p
  exact ⟨Functor.isoWhiskerLeft (shriek j) (higherDirectImageZeroIso p) ≪≫
    Functor.isoWhiskerRight (ShriekFin.clopenIso j) (smallEtalePushforward p) ≪≫
    smallEtalePushforwardComp j p ≪≫ eqToIso (by rw [h]) ≪≫
    WeilConjectures.TraceFormula.Finiteness.pushforwardInvIsoPullback e⟩

end WeilConjectures.Etale
end

end

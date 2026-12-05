-- Prove2me | solution 1 for WeilConjectures.Etale.isConstructibleTorsion_pushforward_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:38:35.75316+00:00
-- url     : https://prove2.me/submissions/f41d37d3-1f6d-49c6-a796-1e7d4fe4fe92

import Mathlib
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isConstructibleTorsion_pushforward_of_isFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Finite direct images preserve constructibility -/
theorem _root_.solution
    {X Y : Scheme.{0}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) := by
  exact WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite
    WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp
    WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp π hG
end

end

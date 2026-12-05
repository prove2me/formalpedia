-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.properTopLevels_readback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:12:25.850754+00:00
-- url     : https://prove2.me/submissions/1d929bc2-41a7-4350-b87c-67b305c44208

import Mathlib
import Definitions.hex_f7.hex_9e.Def_WeilConjectures_PoincareDuality_ProperTopTraceHeavy

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.properTopLevels_readback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Reading the top trace levels through the generator trace of the identity -/
theorem _root_.solution (ℓ : ℕ) [hprime : Fact ℓ.Prime]
    {K : Type} [hK : Field K] [hclosed : IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K))
    [hproper : IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [hsmooth : SmoothOfRelativeDimension d g] (ν : ℕ) :
    letI hidentity : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by
      simpa only [Category.id_comp] using hsmooth
    (properTopLevels ℓ hℓ g hproj d).1.app ν =
      (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫
        (generatorTraces ℓ hℓ (𝟙 X) g hproj d).tr (𝟙 X) ν := by
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

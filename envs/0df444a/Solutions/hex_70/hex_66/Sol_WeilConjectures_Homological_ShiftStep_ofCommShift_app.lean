-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.ofCommShift_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:05.63261+00:00
-- url     : https://prove2.me/submissions/32420331-368e-45f9-ab58-d70d3dd64cc6

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.ofCommShift_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

namespace ShiftStep

/-- Component of the step of a functor commuting with shifts -/
theorem _root_.solution (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] (K : 𝒞) :
    (ofCommShift Φ).app K = (Φ.commShiftIso (1 : ℤ)).hom.app K :=
  rfl

end ShiftStep

end WeilConjectures.Homological
end

end

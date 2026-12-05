-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.ofCommShift_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:32.930218+00:00
-- url     : https://prove2.me/submissions/24c18627-14f1-4553-94f7-9e37ef632f89

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.ofCommShift_comp`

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

/-- The step of a composite of functors commuting with shifts -/
theorem _root_.solution (Φ : 𝒞 ⥤ 𝒟) (Ψ : 𝒟 ⥤ ℰ) [Φ.CommShift ℤ] [Ψ.CommShift ℤ] :
    ofCommShift (Φ ⋙ Ψ) = (ofCommShift Φ).comp (ofCommShift Ψ) := by
  ext K
  rw [comp_app, ofCommShift_app, ofCommShift_app, ofCommShift_app, Functor.commShiftIso_comp_hom_app]

end ShiftStep

end WeilConjectures.Homological
end

end

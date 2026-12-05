-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.leftUnitor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:28.288159+00:00
-- url     : https://prove2.me/submissions/af019e7c-52ac-4dbf-bb9b-1aa811c96bf3

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_60.hex_21.Thm_WeilConjectures_Homological_ShiftStep_id_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.leftUnitor`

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

/-- The left unitor is compatible with steps -/
theorem _root_.solution {Φ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) : Compat ((ShiftStep.id 𝒞).comp σ) σ (Functor.leftUnitor Φ).hom := by
  intro K
  simp [comp_app, id_app]

end ShiftStep

end WeilConjectures.Homological
end

end

-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.of_natTransCommShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:56.933441+00:00
-- url     : https://prove2.me/submissions/86b77b45-83ba-48fa-95b9-249d43293ef1

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.of_natTransCommShift`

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

/-- Transformations commuting with shifts are compatible with the induced steps -/
theorem _root_.solution {Φ Ψ : 𝒞 ⥤ 𝒟} [Φ.CommShift ℤ] [Ψ.CommShift ℤ] (τ : Φ ⟶ Ψ) [NatTrans.CommShift τ ℤ] :
    Compat (ofCommShift Φ) (ofCommShift Ψ) τ := by
  intro K
  exact (NatTrans.shift_app_comm τ (1 : ℤ) K).symm

end ShiftStep

end WeilConjectures.Homological
end

end

-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.isConstructibleTorsion_shriekGen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:05.919151+00:00
-- url     : https://prove2.me/submissions/c582c8d5-8bb6-482c-94b6-4ea1f49efd3c

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen
import Theorems.hex_81.hex_29.Thm_WeilConjectures_Etale_isConstructibleTorsion_shriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.isConstructibleTorsion_shriekGen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Generator sheaves are constructible -/
theorem _root_.solution {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsSeparated j] [QuasiCompact j] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek j (isFiniteLocallyConstant_constant V _))

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

end Sigma

end WeilConjectures.PoincareDuality
end

end

-- Prove2me | solution 1 for WeilConjectures.Tsen.IsC1.of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:32.505987+00:00
-- url     : https://prove2.me/submissions/b2264953-1a40-457d-8699-2e692897c754

import Mathlib
import Definitions.hex_2a.hex_c6.Def_WeilConjectures_Tsen_C1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Tsen.IsC1.of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

section Lang

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

local notation "e" => Module.finrank K L

/-- A finite extension of a C1 field is C1 -/
theorem _root_.solution (hK : IsC1 K) : IsC1 L := by
  intro n d f hf hd hdn
  have he : 0 < e := Module.finrank_pos
  obtain ⟨y, hy, hgy⟩ := hK.exists_zero (normPoly (K := K) (substBasis K f))
    (isHomogeneous_normPoly (isHomogeneous_substBasis hf)) (Nat.mul_pos he hd)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n];
        exact Nat.mul_lt_mul_of_pos_left hdn he)
  rw [eval_normPoly, Algebra.norm_eq_zero_iff, eval_substBasis] at hgy
  refine ⟨fun j ↦ ∑ i, y (j, i) • (bL K L) i, fun h ↦ hy ?_, hgy⟩
  funext ⟨j, i⟩
  have := congr_fun h j
  exact Fintype.linearIndependent_iff.1 (bL K L).linearIndependent (fun i ↦ y (j, i)) this i

end Lang

end WeilConjectures.Tsen
end

end

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Assembly.finite_Hfin
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:38.48705+00:00
-- url     : https://prove2.me/submissions/9342b4d3-c1e9-4df4-a814-1de7a2e19081

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Assembly.finite_Hfin`

SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.11 (dévissage along 0 → ℓM → M → M/ℓM → 0). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Assembly

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency.types false

section Levels

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{u})

/-- **Finiteness at every level** from the level `ℤ/ℓ` (SGA 4 XIV 1.11): induction on `ν` along the exact sequence
`H^i(ℤ/ℓ^ν) → H^i(ℤ/ℓ^{ν+1}) → H^i(ℤ/ℓ)`. -/
theorem _root_.solution (i : ℕ) (h0 : Finite (Hfin ℓ X 0 i)) : ∀ ν, Finite (Hfin ℓ X ν i)
  | 0 => h0
  | ν + 1 => by
    have := solution i h0 ν
    let K := (red0H ℓ X ν i).ker
    have hK : Finite K := by
      change Finite ((red0H ℓ X ν i).ker)
      rw [← range_iotaH]
      exact Finite.of_surjective (fun y : Hfin ℓ X ν i ↦ (⟨iotaH ℓ X ν i y, y, rfl⟩ :
        (iotaH ℓ X ν i).range)) fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
    have hQ : Finite (Hfin ℓ X (ν + 1) i ⧸ K) :=
      Finite.of_injective _ (QuotientAddGroup.kerLift_injective (red0H ℓ X ν i))
    exact Finite.of_addSubgroup_quotient K

end Levels

end WeilConjectures.TraceFormula.Assembly

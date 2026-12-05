-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.frob_apply
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:08:44.046492+00:00
-- url     : https://prove2.me/submissions/e0c40ea6-e25c-4611-a92f-dbc8cc0ac258

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.frob_apply`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

/-- Frobenius acts trivially on points -/
theorem _root_.solution {N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of (ZMod p))} {F : X ⟶ X}
    (hF : IsFrobPow p N f F) (x : X) : F x = x := by
  let y := X.fromSpecResidueField x
  let ψ := Spec.preimage (y ≫ f)
  let _ : Algebra (ZMod p) (X.residueField x) := ψ.hom.toAlgebra
  have : CharP (X.residueField x) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (X.residueField x)).injective p
  have h := hF.2 (X.residueField x) y (Spec.map_preimage (y ≫ f)).symm
  obtain ⟨t, ht⟩ : x ∈ Set.range y := by rw [Scheme.range_fromSpecResidueField]; rfl
  have h2 : F (y t) ∈ Set.range y := by
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  rw [ht, Scheme.range_fromSpecResidueField] at h2
  exact h2

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end

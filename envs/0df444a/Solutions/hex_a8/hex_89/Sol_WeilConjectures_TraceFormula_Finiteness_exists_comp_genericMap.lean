-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_comp_genericMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:53.102259+00:00
-- url     : https://prove2.me/submissions/03fe1dbb-bc1a-4b23-a3df-d87db8d1e0e1

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_comp_genericMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

/-- Field points at the generic point factor through the function field -/
theorem _root_.solution {Ω : Type} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ X)
    (hs : s default = genericPoint X) :
    ∃ ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField, ξ ≫ genericMap X = s := by
  have key : ∀ (x : X) (_ : x = genericPoint X) (f : X.presheaf.stalk x ⟶ CommRingCat.of Ω),
      ∃ ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField,
        ξ ≫ genericMap X = Spec.map f ≫ X.fromSpecStalk x := by
    rintro x rfl f
    exact ⟨Spec.map f, rfl⟩
  have h1 : s (IsLocalRing.closedPoint (CommRingCat.of Ω)) = genericPoint X := by
    rw [← hs]
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨ξ, hξ⟩ := key _ h1 (Scheme.stalkClosedPointTo s)
  exact ⟨ξ, hξ.trans (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s)⟩

end WeilConjectures.TraceFormula.Finiteness
end

end

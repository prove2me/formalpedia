-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.componentDegree_eq_of_normalizations
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:56:23.861159+00:00
-- url     : https://prove2.me/submissions/f7faf8b5-6e3f-404a-8a81-f7bb36b2b4bf

import Mathlib
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Theorems.hex_d1.hex_66.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_degree_pullback_iso
import Theorems.hex_08.hex_19.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_pullback_comp
import Theorems.hex_33.hex_e6.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_models_iso_over

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.componentDegree_eq_of_normalizations`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (H2muEquivZMod)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The component degrees do not depend on the normalizations chosen -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (D E : NormalizedComponents j p)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (i : irreducibleComponents X)
    (z : (mu (reduction P) n).H 2) :
    componentDegree D n hn i z = componentDegree E n hn i z := by
  obtain ⟨e, he⟩ := normalizedComponent_models_iso_over D E i
  let c := reductionInclusion P ≫ p
  let cD := D.map i ≫ c
  let cE := E.map i ≫ c
  have : IsIntegral (D.curve i) := D.integral i
  have : IsIntegral (E.curve i) := E.integral i
  have : IsProper cD := D.proper i
  have : IsProper cE := E.proper i
  have : SmoothOfRelativeDimension 1 cD := D.smooth i
  have : SmoothOfRelativeDimension 1 cE := E.smooth i
  have hOver : e.hom ≫ cE = cD := by
    change e.hom ≫ E.map i ≫ c = D.map i ≫ c
    rw [← Category.assoc, he]
  have hPull := kummer_pullback_comp (E.map i) e.hom c n hn 2 z
  rw [he] at hPull
  change H2muEquivZMod cD n hn (pullbackCoeff (D.map i) (betaMu (D.map i) n) 2 z) =
    H2muEquivZMod cE n hn (pullbackCoeff (E.map i) (betaMu (E.map i) n) 2 z)
  exact (congrArg (H2muEquivZMod cD n hn) hPull).trans
    (kummer_degree_pullback_iso e.hom cD cE hOver n hn _)

end WeilConjectures.CurveTrace.Nonreduced
end

end

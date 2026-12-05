-- Prove2me | solution 1 for WeilConjectures.Etale.kummer_long_exact_affine_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:17.688353+00:00
-- url     : https://prove2.me/submissions/7a524d12-e86e-4b68-af69-00452797b0a7

import Mathlib
import Theorems.hex_f5.hex_30.Thm_WeilConjectures_Etale_kummer_cohomology_affine_curve
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.kummer_long_exact_affine_curve`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Consequences of the Kummer sequence on an affine smooth curve -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) →
      Finite {x : (Gm X).H 1 // n • x = 0} →
        Finite ((mu X n).H 1)) ∧
    Nonempty (((Gm X).H 1 ⧸
        (nsmulAddMonoidHom (α := (Gm X).H 1) n).range) ≃+
      (mu X n).H 2) ∧
    ∀ m : ℕ, Subsingleton ((mu X n).H (m + 3)) := by
  exact WeilConjectures.Etale.kummer_cohomology_affine_curve c n hn
end

end

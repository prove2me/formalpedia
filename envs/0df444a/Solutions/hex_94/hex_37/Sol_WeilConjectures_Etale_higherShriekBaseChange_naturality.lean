-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekBaseChange_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:31.341125+00:00
-- url     : https://prove2.me/submissions/38d2a386-4605-48a3-9b35-c8cd4344b162

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekBaseChange_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.Etale
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

omit [Fact ℓ.Prime] in

/-- The base change map for compactly supported direct images is natural -/
theorem _root_.solution (q : ℕ) {F G : SmallEtaleAbelianSheaf U} (φ : F ⟶ G) :
    (smallEtalePullback v).map ((RfShriek.higher j p q).map φ) ≫
        (higherShriekBaseChange j p j' p' hJ hP q).app G =
      (higherShriekBaseChange j p j' p' hJ hP q).app F ≫
        (RfShriek.higher j' p' q).map ((smallEtalePullback u).map φ) :=
  (higherShriekBaseChange j p j' p' hJ hP q).naturality φ

end WeilConjectures.Etale
end

end

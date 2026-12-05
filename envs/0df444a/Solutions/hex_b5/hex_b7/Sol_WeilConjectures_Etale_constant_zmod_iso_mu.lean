-- Prove2me | solution 1 for WeilConjectures.Etale.constant_zmod_iso_mu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:56.847946+00:00
-- url     : https://prove2.me/submissions/cc8b503b-e095-4470-ad9c-e1dadd296d93

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.constant_zmod_iso_mu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- $\mathbb Z/n\cong\mu_n$ over an algebraically closed field -/
theorem _root_.solution
    {k : Type} [hk : Field k] [hclosed : IsAlgClosed k]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k))
    (n : ℕ) [hn : NeZero n] (hinv : (n : k) ≠ 0) :
    Nonempty (constZN X n ≅ mu X n) := by
  letI hnField : NeZero (n : k) := ⟨hinv⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  exact ⟨constIsoMu c n hζ⟩

end WeilConjectures.Etale
end

end

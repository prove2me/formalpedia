-- Prove2me | solution 1 for Polynomial.henselianTruncation_free_finite_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:48.720871+00:00
-- url     : https://prove2.me/submissions/11d7b8a2-8650-4da3-961d-80a1cc368d7b

import Mathlib
import Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianTruncation_free_finite_finrank`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open IsLocalRing
open WeilConjectures.Etale
open WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.Henselization

namespace Polynomial

/-- $R\langle t\rangle/(t^{n+1})$ is free of rank $n+1$ -/
theorem _root_.solution
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    Module.Free R (henselianTruncationRing R n) ∧
      Module.Finite R (henselianTruncationRing R n) ∧
        Module.finrank R (henselianTruncationRing R n) = n + 1 := by
  let b := henselianTruncationBasis R n
  let freeTruncation : Module.Free R (henselianTruncationRing R n) := Module.Free.of_basis b
  let finiteTruncation : Module.Finite R (henselianTruncationRing R n) := Module.Finite.of_basis b
  refine ⟨freeTruncation, finiteTruncation, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end Polynomial
end

end

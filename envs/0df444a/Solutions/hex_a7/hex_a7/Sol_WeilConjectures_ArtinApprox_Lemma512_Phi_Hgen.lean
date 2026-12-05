-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:37.789009+00:00
-- url     : https://prove2.me/submissions/0e4d8b2f-6b60-45e0-ad48-56caccdff0d4

import Mathlib
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

section Generic

variable (K : Type u) [Field K] (n m d : ℕ)

variable {K n m d}

/-- Specializing the generic substitution -/
theorem _root_.solution (v : Vars m d → MvPowerSeries (Fin n) K)
    (p : MvPolynomial (Fin (n + 1) ⊕ Fin m) K) :
    Φ v (Hgen K n m d p) = MvPolynomial.aeval (Sum.elim MvPowerSeries.X (ystar v)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [Hgen, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Φ_apply,
      Polynomial.map_C, embedPoly_C, MvPolynomial.algebraMap_eq]
    rw [show (spec v).toRingHom (MvPolynomial.C a) = MvPowerSeries.C a by
      simp [spec, MvPowerSeries.algebraMap_apply], incl_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq =>
    rw [Hgen, map_add, map_add, ← Hgen, ← Hgen, hp, hq, map_add]
  | mul_X p i hp =>
    rw [Hgen, map_mul, map_mul, ← Hgen, hp, MvPolynomial.aeval_X, Φ_vecGen, map_mul,
      MvPolynomial.aeval_X]

end Generic

end WeilConjectures.ArtinApprox.Lemma512
end

end

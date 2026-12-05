-- Prove2me | solution 1 for WeilConjectures.Etale.mem_map_C_of_map_residueField_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:14.036375+00:00
-- url     : https://prove2.me/submissions/9ca09623-cef8-4c44-a8fb-ca0393c01351

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_map_C_of_map_residueField_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

variable {R : Type} [CommRing R]

/-- Polynomials vanishing in $\kappa(\mathfrak p)[X]$ lie in $\mathfrak pR[X]$ -/
theorem _root_.solution (p : Ideal R) [p.IsPrime] {f : R[X]}
    (hf : f.map (algebraMap R p.ResidueField) = 0) : f ∈ p.map C := by
  rw [Ideal.mem_map_C_iff]
  intro n
  have := congrArg (fun F : p.ResidueField[X] ↦ F.coeff n) hf
  simp only [coeff_map, coeff_zero] at this
  exact (Ideal.algebraMap_residueField_eq_zero).mp this

end WeilConjectures.Etale
end

end

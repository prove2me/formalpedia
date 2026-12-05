-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalRing_adjoinRoot_X_pow_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:13.356973+00:00
-- url     : https://prove2.me/submissions/07712e3b-b561-4965-afda-60bec391b8ca

import Mathlib
import Theorems.hex_01.hex_19.Thm_WeilConjectures_Etale_eq_span_root_of_isMaximal
import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalRing_adjoinRoot_X_pow_sub_C`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)

include hπ he in
/-- $A[x]/(x^e-\pi)$ is local -/
theorem _root_.solution : IsLocalRing (AdjoinRoot (X ^ e - C π)) := by
  have : IsDomain (AdjoinRoot (X ^ e - C π)) := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (AdjoinRoot (X ^ e - C π))
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => ?_⟩
  rw [eq_span_root_of_isMaximal π hπ e he N, eq_span_root_of_isMaximal π hπ e he M]

end WeilConjectures.Etale

end

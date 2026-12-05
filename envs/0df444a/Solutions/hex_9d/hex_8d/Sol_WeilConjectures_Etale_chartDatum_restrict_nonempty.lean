-- Prove2me | solution 1 for WeilConjectures.Etale.chartDatum_restrict_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:37.473389+00:00
-- url     : https://prove2.me/submissions/197f773c-ca5c-4614-8eac-8fc09b535907

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartDatum_restrict_nonempty`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Chart data restrict along open immersions -/
theorem _root_.solution (K : Type) [Field K] (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P)
    (p : P ⟶ Spec (.of K)) {W W' : Scheme.{0}} (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion b]
    (hι : Nonempty (ChartDatum K d j p ι)) : Nonempty (ChartDatum K d j p (b ≫ ι)) :=
  ⟨hι.some.restrict b⟩

end WeilConjectures.Etale
end

end

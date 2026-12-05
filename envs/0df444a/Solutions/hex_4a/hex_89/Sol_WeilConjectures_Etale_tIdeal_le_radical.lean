-- Prove2me | solution 1 for WeilConjectures.Etale.tIdeal_le_radical
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:00.852806+00:00
-- url     : https://prove2.me/submissions/508a3500-4121-47e3-8820-3366c4a5235d

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tIdeal_le_radical`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- $J\subseteq\sqrt I$ implies $J[t]+(t)\subseteq\sqrt{I[t]+(t)}$ -/
theorem _root_.solution (C : Type) [CommRing C] (I J : Ideal C) (h : J ≤ I.radical) :
    tIdeal C J ≤ (tIdeal C I).radical := by
  unfold tIdeal
  refine sup_le ?_ (le_trans le_sup_right Ideal.le_radical)
  calc J.map Polynomial.C ≤ (I.radical).map Polynomial.C := Ideal.map_mono h
    _ ≤ (I.map Polynomial.C).radical := (Ideal.map_radical_le _)
    _ ≤ (I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).radical := Ideal.radical_mono le_sup_left

end WeilConjectures.Etale
end

end

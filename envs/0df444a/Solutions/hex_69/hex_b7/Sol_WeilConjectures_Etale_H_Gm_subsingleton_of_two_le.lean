-- Prove2me | solution 1 for WeilConjectures.Etale.H_Gm_subsingleton_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:22.487933+00:00
-- url     : https://prove2.me/submissions/172a1668-e0a8-44b2-b261-a50091ded0df

import Mathlib
import Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_70.hex_91.Def_WeilConjectures_Etale_GenericLerayHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.H_Gm_subsingleton_of_two_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

include c in

/-- $H^q(X,\mathbb G_m)=0$ for $q\ge 2$ on a smooth curve over an algebraically closed field -/
theorem _root_.solution (n : ℕ) : Subsingleton ((Gm X).H (n + 2)) := by
  have := isLocallyNoetherian_of_curve c
  exact H_subsingleton_of_acyclic (divSeq_shortExact c) n
    (H_pushforward_Gm_subsingleton c (n + 1)) (H_D_etale_subsingleton (P := kPts c) n)

end WeilConjectures.Etale
end

end

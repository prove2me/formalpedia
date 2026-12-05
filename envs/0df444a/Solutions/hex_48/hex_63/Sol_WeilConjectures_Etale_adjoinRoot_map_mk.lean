-- Prove2me | solution 1 for WeilConjectures.Etale.adjoinRoot_map_mk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:41.422727+00:00
-- url     : https://prove2.me/submissions/c555a907-602b-4d78-b7dd-9dccde567087

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.adjoinRoot_map_mk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial

namespace WeilConjectures.Etale

/-- Functoriality of adjoining a root on classes -/
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X])
    (r : R[X]) :
    AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.mk p r) = AdjoinRoot.mk (p.map f) (r.map f) := by
  have h : (AdjoinRoot.map f p (p.map f) dvd_rfl).comp (AdjoinRoot.mk p) =
      (AdjoinRoot.mk (p.map f)).comp (mapRingHom f) := by
    ext x
    · simp [AdjoinRoot.mk_C]
    · simp
  exact RingHom.congr_fun h r

end WeilConjectures.Etale

end

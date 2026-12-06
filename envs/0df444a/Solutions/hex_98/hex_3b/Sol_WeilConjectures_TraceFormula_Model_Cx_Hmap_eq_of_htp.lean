-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:20.642175+00:00
-- url     : https://prove2.me/submissions/252f869a-e5f1-4ab8-9893-88e570aed712

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] Cx.acg Cx.mod

namespace Cx

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : Cx.{u, v} R} {D : Cx.{u', v'} S} {E : Cx.{u'', v''} T}

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

/-- Homotopic chain maps induce the same map on homology -/
theorem _root_.solution (hf : IsChain C D f) (hg : IsChain C D g) (h : Htp C D f g) (i : ℕ)
    (x : C.H i) : Hmap hg i x = Hmap hf i x := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [Hmap_cls, Hmap_cls, D.cls_eq_cls_iff, cycMap_coe, cycMap_coe, hs i z, add_sub_cancel_left]
  have hz : C.d i (z : C.X i) = 0 := z.2
  cases i with
  | zero =>
    rw [hc_zero_apply, hz, map_zero]
    exact zero_mem _
  | succ i =>
    rw [hc_succ_apply, hz, map_zero, add_zero]
    exact ⟨_, rfl⟩

end Chain

end Cx

end WeilConjectures.TraceFormula.Model
end

end

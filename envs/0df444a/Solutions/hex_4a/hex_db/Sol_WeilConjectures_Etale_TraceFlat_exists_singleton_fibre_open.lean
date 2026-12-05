-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_singleton_fibre_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:41:56.361568+00:00
-- url     : https://prove2.me/submissions/98cf4ad3-6c7d-4904-95d2-87860803405c

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_singleton_fibre_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

variable [IsFinite f] [IsAlgClosed K]

omit [IsAlgClosed K] in

/-- Points of a finite geometric fibre are open -/
theorem _root_.solution (t : FibPt f s) :
    ∃ (P : Scheme.{0}) (i : P ⟶ pullback s f), IsOpenImmersion i ∧
      Set.range i = {geometricLift f s t default} := by
  obtain ⟨B, ψ, e, hfin, he⟩ := exists_spec_model f s
  let : Algebra K B := ψ.hom.toAlgebra
  let : Module.Finite K B := hfin
  let : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let U : (pullback s f).Opens :=
    ⟨{geometricLift f s t default}, by
      let : DiscreteTopology (Spec B) := inferInstanceAs (DiscreteTopology (PrimeSpectrum B))
      have h : IsOpen ({e.hom (geometricLift f s t default)} : Set (Spec B)) := isOpen_discrete _
      have hp := h.preimage e.hom.continuous
      convert hp using 1
      ext x
      exact ⟨fun hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl,
        fun hx ↦ Set.mem_singleton_iff.mpr
          (e.hom.injective (Set.mem_singleton_iff.mp hx))⟩⟩
  exact ⟨U.toScheme, U.ι, inferInstance, U.range_ι⟩

end WeilConjectures.Etale.TraceFlat
end

end

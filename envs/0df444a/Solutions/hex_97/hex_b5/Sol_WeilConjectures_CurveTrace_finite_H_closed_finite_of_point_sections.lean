-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_H_closed_finite_of_point_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:22.745544+00:00
-- url     : https://prove2.me/submissions/f6c42607-b009-4d86-97ee-fdb41180b9ee

import Mathlib
import Definitions.hex_7b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_H_closed_finite_of_point_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

include c in

/-- Pushforwards from a finite closed subscheme have finite cohomology -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Z)
    (hpt : FinitePointSections ((smallEtalePushforward i).obj G)) (q : ℕ) :
    Finite (((smallEtalePushforward i).obj G).H q) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  have : Finite Z := finite_of_isFinite (i ≫ c)
  let S := (Set.finite_range i).toFinset
  have hS : ∀ x ∈ S, IsClosed ({x} : Set X) := by
    intro x hx
    obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hx
    have hd := (i ≫ c).isDiscrete_preimage_singleton ((i ≫ c) z)
    have he : (i ≫ c) ⁻¹' {(i ≫ c) z} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [he, isDiscrete_iff_discreteTopology] at hd
    have hz : IsClosed ({(⟨z, trivial⟩ : (Set.univ : Set Z))} : Set (Set.univ : Set Z)) :=
      isClosed_discrete _
    have hz' : IsClosed ({z} : Set Z) := by
      simpa only [Set.image_singleton] using isClosed_univ.isClosedMap_subtype_val _ hz
    simpa only [Set.image_singleton] using i.isClosedMap _ hz'
  exact finite_H_of_suppIn c S hS _ (by simpa [S] using suppIn_closed_push i G)
    hpt q

end WeilConjectures.CurveTrace
end

end

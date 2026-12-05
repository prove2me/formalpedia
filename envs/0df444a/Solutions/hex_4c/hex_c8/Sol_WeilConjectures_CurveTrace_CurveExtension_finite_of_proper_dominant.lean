-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.finite_of_proper_dominant
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:53.190641+00:00
-- url     : https://prove2.me/submissions/bea47cee-e1e6-48a2-87cb-d3449d52e23c

import Mathlib
import Definitions.hex_ef.hex_58.Def_WeilConjectures_CurveTrace_LccCurveFiniteMap
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.finite_of_proper_dominant`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (d : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 d]

include c d in

/-- A proper dominant morphism of smooth curves is finite -/
theorem _root_.solution [QuasiCompact c] (f : X ⟶ Y)
    [IsProper f] [IsDominant f] : IsFinite f := by
  have hf := map_generic f
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    rcases isClosed_or_eq_genericPoint d y with hy | rfl
    · let U : X.Opens := ⟨(f ⁻¹' {y})ᶜ, (hy.preimage f.continuous).isOpen_compl⟩
      have hη : genericPoint X ∈ U := by
        change f (genericPoint X) ∉ ({y} : Set Y)
        rw [hf]
        intro h
        exact generic_not_closed d ((Set.mem_singleton_iff.1 h) ▸ hy)
      simpa [U] using
        AlgebraicCurve.finite_compl_of_isOpen c U ⟨genericPoint X, hη⟩
    · apply Set.Finite.subset (Set.finite_singleton (genericPoint X))
      intro x hx
      rcases isClosed_or_eq_genericPoint c x with hclosed | hgen
      · have hclosed' : IsClosed ({f x} : Set Y) := by
          simpa only [Set.image_singleton] using f.isClosedMap _ hclosed
        exact (generic_not_closed d ((Set.mem_singleton_iff.1 hx) ▸ hclosed')).elim
      · exact hgen
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WeilConjectures.CurveTrace.CurveExtension
end

end

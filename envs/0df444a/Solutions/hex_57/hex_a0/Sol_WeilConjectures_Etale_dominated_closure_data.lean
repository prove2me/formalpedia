-- Prove2me | solution 1 for WeilConjectures.Etale.dominated_closure_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:47.702951+00:00
-- url     : https://prove2.me/submissions/d8cbac5d-a557-41aa-aade-00a69e5ac877

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominated_closure_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

/-- The scheme-theoretic closure of a dominating model is again a dominating model -/
theorem _root_.solution {K : Type} [Field K] {X P T : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a]
    (ha : LocallyProjective K a) (hua : u ≫ a = j) (gT : T ⟶ Spec (.of K)) [LocallyOfFiniteType gT] :
    IsPullback u.toImage (𝟙 X) u.imageι u ∧ IsPullback u.toImage (𝟙 X) (u.imageι ≫ a) j ∧
      LocallyProjective K u.imageι ∧ LocallyProjective K (u.imageι ≫ a) := by
  have h1 := WeilConjectures.TraceFormula.Glue.isPullback_toImage_of_section u (𝟙 T) u (Category.comp_id u)
  rw [Category.comp_id] at h1
  have hι : LocallyProjective K u.imageι :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K gT u.imageι
  exact ⟨h1, WeilConjectures.TraceFormula.Glue.isPullback_toImage_of_section u a j hua, hι,
    WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed u.imageι ha⟩

end WeilConjectures.Etale
end

end

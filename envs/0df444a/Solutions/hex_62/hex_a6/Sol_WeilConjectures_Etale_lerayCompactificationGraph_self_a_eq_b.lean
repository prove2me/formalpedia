-- Prove2me | solution 1 for WeilConjectures.Etale.lerayCompactificationGraph_self_a_eq_b
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:53.643537+00:00
-- url     : https://prove2.me/submissions/af52e095-1d1a-4c03-a564-b8cecc7c3a3e

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph
import Theorems.hex_e0.hex_5f.Thm_WeilConjectures_Etale_ext_of_toImage_of_isSeparated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayCompactificationGraph_self_a_eq_b`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The compactification graph of a model with itself has equal projections -/
theorem _root_.solution {K : Type} [Field K] {X P S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (h : j ≫ p = (𝟙 X ≫ j) ≫ p) :
    (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).a =
      (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).b := by
  have hl := (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).left
  have hr := (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).right
  exact ext_of_toImage_of_isSeparated (pullback.lift j (𝟙 X ≫ j) h) p
    (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).overBase
    (hl.trans ((hr.trans (Category.id_comp j)).symm))

end WeilConjectures.Etale
end

end

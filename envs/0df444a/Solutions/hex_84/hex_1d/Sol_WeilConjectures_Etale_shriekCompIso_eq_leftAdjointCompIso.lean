-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCompIso_eq_leftAdjointCompIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:40.894252+00:00
-- url     : https://prove2.me/submissions/b7d59294-1cdb-45dc-a950-8a10e42c1a39

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCompIso_eq_leftAdjointCompIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

/-- The composition isomorphism of extensions by zero is induced by adjunction -/
theorem _root_.solution {U V Z : Scheme.{u}} (j : U ⟶ V) (k : V ⟶ Z) [Etale j] [Etale k] :
    shriekCompIso j k = (Adjunction.leftAdjointCompIso (shriekAdj j) (shriekAdj k) (shriekAdj (j ≫ k))
      (restrCompIso j k).symm).symm := by
  apply Iso.ext
  apply (conjugateEquiv ((shriekAdj j).comp (shriekAdj k)) (shriekAdj (j ≫ k))).injective
  rw [Iso.symm_hom, Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  apply NatTrans.ext
  funext F
  simp [shriekCompIso, Adjunction.leftAdjointUniq, conjugateIsoEquiv, conjugateEquiv_apply_app]
  have n1 := (restrCompIso j k).inv.naturality
    ((shriek k).map ((shriekAdj j).counit.app ((restr k).obj F)) ≫ (shriekAdj k).counit.app F)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at n1
  erw [← n1]
  have u := (shriekAdj k).unit.naturality ((shriekAdj j).counit.app ((restr k).obj F))
  simp only [Functor.id_map, Functor.comp_map] at u
  have tk := (shriekAdj k).right_triangle_components F
  have tj := (shriekAdj j).right_triangle_components ((restr k).obj F)

  rw [← Functor.map_comp_assoc (restr j)]
  erw [← u]
  rw [Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc (restr j) _ ((restr k).map _)]
  erw [tk]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% tj]
  exact Category.id_comp _

end WeilConjectures.Etale
end

end

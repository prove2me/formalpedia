-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_transpose
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:11.720943+00:00
-- url     : https://prove2.me/submissions/08bca159-a874-4e1b-a2aa-899d3fbde075

import Mathlib
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_transpose`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Section

variable {V P C : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (a : V ⟶ C)

end Section

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison $(f\circ a)_!\to f_*a_!$ is the adjoint of the graph unit -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf V) :
    ((shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))).unit.app G ≫
      (smallEtalePullback (a ≫ f)).map ((shriekCompFiniteMap a f).app G) =
      (shriekCompFiniteUnit a f).app G := by
  let A := (shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))
  have h := (A.homEquiv G ((shriek a ⋙ smallEtalePushforward f).obj G)).apply_symm_apply
    ((shriekCompFiniteUnit a f).app G)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h
  have hm : (shriekCompFiniteMap a f).app G =
      (shriek (a ≫ f)).map ((shriekCompFiniteUnit a f).app G) ≫
        A.counit.app ((shriek a ⋙ smallEtalePushforward f).obj G) := by
    simp only [shriekCompFiniteMap, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.rightUnitor_hom_app, Functor.id_obj, Category.id_comp, Category.comp_id]
    change _ ≫ (A.counit.app ((shriek a ⋙ smallEtalePushforward f).obj G) ≫ 𝟙 _) = _
    rw [Category.comp_id]
  rw [hm]
  exact h

end WeilConjectures.Etale.TraceFlat
end

end

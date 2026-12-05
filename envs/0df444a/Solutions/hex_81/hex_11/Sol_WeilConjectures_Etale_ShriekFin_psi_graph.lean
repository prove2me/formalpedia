-- Prove2me | solution 1 for WeilConjectures.Etale.ShriekFin.psi_graph
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:56.575176+00:00
-- url     : https://prove2.me/submissions/ce79a244-75b2-4786-a477-dabe0b53b4ce

import Mathlib
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShriekFin.psi_graph`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Theta

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- The unit for a finite étale map restricts to the identity along the graph -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale) (a : ToType (F.obj.obj (op V))) :
    F.obj.map (graph π V).op (((psi π).app F).hom.app (op V) a) = a := by
  rw [psi_apply, map_map_apply, graph_comp_eV, ← map_map_apply]
  have hβ := (NatTrans.naturality_apply ((betaNat π).app F).hom (graphP π V).op
    (F.obj.map (nV π V).op a)).symm
  refine (congrArg (F.obj.map (gV' π V).op) hβ).trans ?_
  have hk := map_map_apply F ((smallEtaleBaseChange (pullback.diagonal π)).map (graphP π V))
    (nV π V) a
  have hc : ((restrAdj (pullback.diagonal π)).counit.app F).hom.app (op V)
      (F.obj.map ((smallEtaleBaseChange (pullback.diagonal π)).map (graphP π V) ≫ nV π V).op a) =
        a := by
    rw [restrAdj_counit_apply, map_map_apply, unit_graphP_nV]
    change F.obj.map (𝟙 (op V)) a = a
    rw [F.obj.map_id]
    rfl
  have hq : ((smallEtalePushforward (pullback.diagonal π)).obj F).obj.map (graphP π V).op
      (F.obj.map (nV π V).op a) = ((rho (pullback.diagonal π)).inv.app F).hom.app (op V) a := by
    refine hk.trans ?_
    refine (congrArg (fun φ ↦ φ.hom.app (op V) (F.obj.map
      ((smallEtaleBaseChange (pullback.diagonal π)).map (graphP π V) ≫ nV π V).op a))
      ((rho (pullback.diagonal π)).hom_inv_id_app F)).symm.trans ?_
    exact congrArg (((rho (pullback.diagonal π)).inv.app F).hom.app (op V)) hc
  rw [hq]
  have habs := congrArg (fun φ ↦ φ.hom.app (op V) a) (rho_inv_betaNat π F)
  refine (congrArg (F.obj.map (gV' π V).op) habs).trans ?_
  change F.obj.map (gV' π V).op (F.obj.map (gV π V).op a) = a
  rw [map_map_apply, gV'_gV]
  change F.obj.map (𝟙 (op V)) a = a
  rw [F.obj.map_id]
  rfl

end Theta

end WeilConjectures.Etale.ShriekFin
end

end

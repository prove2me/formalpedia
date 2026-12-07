-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:15.685381+00:00
-- url     : https://prove2.me/submissions/d64037bd-1f0e-49d0-a7c7-42e7ed43122f

import Mathlib
import Definitions.hex_eb.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_tZ from Definitions.hex_eb.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

namespace WeilConjectures.PoincareDuality.TraceFK
open private higherGlobalSection_tZ from Definitions.hex_eb.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)

set_option backward.isDefEq.respectTransparency.types false in

/-- Global classes in higher direct images commute with base change -/
theorem _root_.solution
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] (q : ℕ) {F : SmallEtaleAbelianSheaf Y}
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) F q) :
    ((higherDirectImage f' q).obj ((smallEtalePullback g').obj F)).obj.map (tZ g).op
      ((higherDirectImageToPush h q F).hom.app (op (topEtale X)) (higherGlobalSection f q x)) =
        higherGlobalSection f' q (res g' F q x) := by
  let F' := (smallEtalePullback g').obj F
  let T := topEtale X
  let y := (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y)).map (inv (tZ f)))).comp x (zero_add q)
  rw [higherGlobalSection_tZ f q, ShStalk.toPush_toHigherDirectImage h q F T y,
    higherGlobalSection_tZ f' q]
  have hn := ConcreteCategory.congr_hom
    ((toHigherDirectImage f' q F').naturality (tZ g).op) (relHBaseChange h q F T y)
  simp only [ConcreteCategory.comp_apply] at hn
  rw [← hn]
  congr 1
  rw [relH_obj_map_apply, relHBaseChange_apply, Gabber.res_apply]
  dsimp only [y]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  exact congrArg (fun k ↦ (Ext.mk₀ k).comp (x.mapExactFunctor (smallEtalePullback g'))
    (zero_add q)) (bcFree_terminal h)

end WeilConjectures.PoincareDuality.TraceFK
end

end

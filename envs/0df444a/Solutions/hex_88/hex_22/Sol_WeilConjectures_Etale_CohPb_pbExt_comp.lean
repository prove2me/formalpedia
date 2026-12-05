-- Prove2me | solution 1 for WeilConjectures.Etale.CohPb.pbExt_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:47.703817+00:00
-- url     : https://prove2.me/submissions/4514d158-27f9-4f7c-820f-25eb540f088a

import Mathlib
import Theorems.hex_ec.hex_94.Thm_WeilConjectures_Etale_CohPb_pullbackFreeIso_comp_inv
import Theorems.hex_7a.hex_b3.Thm_WeilConjectures_ExtMap_mapExactFunctor_iso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohPb.pbExt_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B C : Scheme.{u}}

/-- Pullback of étale cohomology classes is functorial for composition -/
theorem _root_.solution (a : A ⟶ B) (b : B ⟶ C) (q : ℕ) (G : SmallEtaleAbelianSheaf C) (W : C.Etale)
    x : pbExt (a ≫ b) q G W x =
      (Ext.mk₀ ((freeSheafFunctor _).map ((bcComp a b).hom.app W))).comp
        ((pbExt a q _ _ (pbExt b q G W x)).comp
          (Ext.mk₀ ((smallEtalePullbackComp a b).inv.app G)) (add_zero q)) (zero_add q) := by
  rw [pbExt_apply, ExtMap.mapExactFunctor_iso (smallEtalePullback b ⋙ smallEtalePullback a)
    (smallEtalePullback (a ≫ b)) (smallEtalePullbackComp a b).symm x,
    ExtMap.mapExactFunctor_comp_functor, pbExt_apply, pbExt_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Iso.symm_inv, Iso.symm_hom, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, pullbackFreeIso_comp_inv]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Category.assoc]

end WeilConjectures.Etale.CohPb
end

end

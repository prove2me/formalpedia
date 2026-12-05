-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.res_etaleMVDelta
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:00.787192+00:00
-- url     : https://prove2.me/submissions/d65c7181-8d64-4261-8668-13234949e9f9

import Mathlib
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.res_etaleMVDelta`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B : Scheme.{u}} (a : A ⟶ B) (U V : B.Etale) (U' V' : A.Etale)
  (u : U' ⟶ (smallEtaleBaseChange a).obj U) (v : V' ⟶ (smallEtaleBaseChange a).obj V)
  (w : etaleInter U' V' ⟶ (smallEtaleBaseChange a).obj (etaleInter U V))
  (hu : pullback.fst (toTermObj U') (toTermObj V') ≫ u =
    w ≫ (smallEtaleBaseChange a).map (pullback.fst (toTermObj U) (toTermObj V)))
  (hv : pullback.snd (toTermObj U') (toTermObj V') ≫ v =
    w ≫ (smallEtaleBaseChange a).map (pullback.snd (toTermObj U) (toTermObj V)))

variable [Mono U.hom] [Mono V.hom] [Mono U'.hom] [Mono V'.hom]
  (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)
  (hUV' : Set.range U'.hom ∪ Set.range V'.hom = Set.univ)

include hu hv in

/-- Restriction of the Mayer–Vietoris boundary -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf B) (q : ℕ)
    (y : Ext (freeSheaf (smallEtaleSiteTopology B) (etaleInter U V)) G q) :
    res a G (q + 1) (etaleMVDelta U V hUV G q y) =
      etaleMVDelta U' V' hUV' _ q
        ((Ext.mk₀ ((freeSheafFunctor _).map w)).comp (CohPb.pbExt a q G _ y) (zero_add q)) := by
  have hS := etaleMV_shortExact U V hUV
  have hS' := etaleMV_shortExact U' V' hUV'
  have hnat := hS'.extClass_naturality (hS.map_of_exact (smallEtalePullback a))
    (mvPbMap a U V U' V' u v w hu hv)
  rw [← Ext.mapExactFunctor_extClass] at hnat
  have e1 : res a G (q + 1) (etaleMVDelta U V hUV G q y) =
      (Ext.mk₀ (tau a)).comp ((hS.extClass.comp y (add_comm 1 q)).mapExactFunctor
        (smallEtalePullback a)) (zero_add _) := rfl
  have e2 : ∀ z, etaleMVDelta U' V' hUV' ((smallEtalePullback a).obj G) q z =
      hS'.extClass.comp z (add_comm 1 q) := fun _ ↦ rfl
  rw [e1, e2, CohPb.pbExt_apply, Ext.mapExactFunctor_comp]
  have e3 : tau a = (mvPbMap a U V U' V' u v w hu hv).τ₃ := rfl
  rw [e3, ← Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 q) (by lia), ← hnat,
    Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ _),
    Ext.mk₀_comp_mk₀]
  · rfl
  · exact hS

end WeilConjectures.HigherDirectImage.Curve
end

end

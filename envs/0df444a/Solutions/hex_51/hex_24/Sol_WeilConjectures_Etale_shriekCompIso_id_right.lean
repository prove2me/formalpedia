-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCompIso_id_right
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:20.025003+00:00
-- url     : https://prove2.me/submissions/a5d76943-bb56-438f-817b-fd35f0f498cf

import Mathlib
import Theorems.hex_a3.hex_2d.Thm_WeilConjectures_Etale_conjugateEquiv_ofNatIsoRight_left
import Theorems.hex_f9.hex_e2.Thm_WeilConjectures_Etale_conjugateEquiv_shriekIdIso_hom
import Theorems.hex_d0.hex_d2.Thm_WeilConjectures_Etale_restrCompIso_id_right

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCompIso_id_right`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem ctn_conj_eqToHom {A B : Scheme.{0}} {e e' : A ⟶ B} [Etale e] [Etale e']
    (h : e = e') (hs : shriek e = shriek e') (hr : restr e' = restr e) :
    conjugateEquiv (shriekAdj e') (shriekAdj e) (eqToHom hs) = eqToHom hr := by
  subst h
  simp [conjugateEquiv_id]

private theorem ctn_conj_leftAdjointUniq_hom {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq adj2).hom = 𝟙 G := by
  simp [Adjunction.leftAdjointUniq]

private theorem ctn_conj_shriekCompIso_hom {X T V : Scheme.{0}} (j : X ⟶ T) [Etale j] (k : T ⟶ V) [Etale k] :
    conjugateEquiv ((shriekAdj j).comp (shriekAdj k)) (shriekAdj (j ≫ k))
      (shriekCompIso j k).hom = (restrCompIso j k).inv := by
  have h := conjugateEquiv_ofNatIsoRight_left ((shriekAdj j).comp (shriekAdj k))
    (restrCompIso j k).symm (shriekAdj (j ≫ k)) (shriekCompIso j k).hom
  rw [shriekCompIso, ctn_conj_leftAdjointUniq_hom] at h
  rw [shriekCompIso]
  exact (Iso.hom_comp_eq_id (restrCompIso j k)).mp (by simpa using h.symm)

/-- Right unit law for the composition isomorphism of extensions by zero -/
theorem _root_.solution {X T : Scheme.{0}} (v : X ⟶ T) [Etale v] :
    (shriekCompIso v (𝟙 T)).hom ≫ Functor.whiskerLeft (shriek v) (shriekIdIso T).hom ≫
        (Functor.rightUnitor (shriek v)).hom =
      eqToHom (by simp only [Category.comp_id]) := by
  apply (conjugateEquiv (shriekAdj v) (shriekAdj (v ≫ 𝟙 T))).injective
  rw [← conjugateEquiv_comp (shriekAdj v) ((shriekAdj v).comp (shriekAdj (𝟙 T)))
      (shriekAdj (v ≫ 𝟙 T)),
    ← conjugateEquiv_comp (shriekAdj v) ((shriekAdj v).comp Adjunction.id)
      ((shriekAdj v).comp (shriekAdj (𝟙 T))),
    conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft, conjugateEquiv_shriekIdIso_hom,
    ctn_conj_shriekCompIso_hom,
    ctn_conj_eqToHom (Category.comp_id v) _ (by simp only [Category.comp_id])]
  have d0 := restrCompIso_id_right v
  have hinv : (restrCompIso v (𝟙 T)).inv =
      Functor.whiskerRight (restrIdIso T).hom (restr v) ≫ (Functor.leftUnitor (restr v)).hom ≫
        eqToHom (by simp only [Category.comp_id]) := by
    rw [← cancel_epi (restrCompIso v (𝟙 T)).hom, Iso.hom_inv_id, ← Category.assoc,
      ← Category.assoc, Category.assoc _ _ (Functor.leftUnitor (restr v)).hom, d0, eqToHom_trans,
      eqToHom_refl]
  rw [hinv]
  ext F : 2
  simp [← Functor.map_comp]

end WeilConjectures.Etale
end

end

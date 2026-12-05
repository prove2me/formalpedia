-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.exists_ringEquiv_stalk_pullback_closedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:31.406065+00:00
-- url     : https://prove2.me/submissions/2d13e1fd-f42f-460e-9a3d-9e4c1c3feb2d

import Mathlib
import Theorems.hex_59.hex_80.Thm_WeilConjectures_CurveTrace_Nonreduced_quot_alg
import Theorems.hex_dc.hex_24.Thm_WeilConjectures_CurveTrace_Nonreduced_quot_ker
import Theorems.hex_b3.hex_5a.Thm_AlgebraicGeometry_exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.exists_ringEquiv_stalk_pullback_closedImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace WeilConjectures.CurveTrace.Nonreduced

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem quot_model {R : Type u} [CommRing R] {Z W : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of R))
    (I : Ideal R)
    (θ : W ⟶ pullback g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))) [IsIso θ] (n : W ⟶ Z)
    (hn : θ ≫ pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))) = n) (w : W) :
    ∃ e : W.presheaf.stalk w ≃+*
        (Z.presheaf.stalk (n.base w) ⧸
          I.map ((Z.presheaf.germ ⊤ (n.base w) trivial).hom.comp
            (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))),
      ∀ b : Z.presheaf.stalk (n.base w), e ((n.stalkMap w).hom b) = Ideal.Quotient.mk _ b := by
  subst hn
  letI alg : Algebra R (Z.presheaf.stalk
      ((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).base (θ.base w))) :=
    ((Z.presheaf.germ ⊤ ((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).base
      (θ.base w)) trivial).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
  obtain ⟨𝔮, h𝔮, e₀, hc, hfst, -⟩ :=
    AlgebraicGeometry.exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd Z g (R ⧸ I)
      (θ.base w)
  obtain ⟨e₁, he₁⟩ := WeilConjectures.CurveTrace.Nonreduced.quot_alg (R := R) I 𝔮 hc
  have : IsIso (θ.stalkMap w) := inferInstance
  refine ⟨((asIso (θ.stalkMap w)).symm.commRingCatIsoToRingEquiv.trans e₀).trans e₁, fun b => ?_⟩
  have hcomp : ((θ ≫ pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).stalkMap w).hom b =
      (θ.stalkMap w).hom (((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).stalkMap
        (θ.base w)).hom b) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  rw [hcomp]
  have hinv : (asIso (θ.stalkMap w)).symm.commRingCatIsoToRingEquiv ((θ.stalkMap w).hom
      (((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).stalkMap (θ.base w)).hom b)) =
      ((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))).stalkMap (θ.base w)).hom b := by
    show (inv (θ.stalkMap w)).hom ((θ.stalkMap w).hom _) = _
    rw [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]
  show e₁ (e₀ ((asIso (θ.stalkMap w)).symm.commRingCatIsoToRingEquiv _)) = _
  rw [hinv, hfst b, he₁ b]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Local rings of a base change of a closed immersion are quotients -/
theorem _root_.solution {R : Type u} [CommRing R] {X' Z : Scheme.{u}}
    (i : X' ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion i] (g : Z ⟶ Spec (CommRingCat.of R))
    (w : ↥(pullback i g)) :
    ∃ e : (pullback i g).presheaf.stalk w ≃+*
        (Z.presheaf.stalk ((pullback.snd i g).base w) ⧸
          (RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
            ((Z.presheaf.germ ⊤ ((pullback.snd i g).base w) trivial).hom.comp
              (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))),
      ∀ b : Z.presheaf.stalk ((pullback.snd i g).base w),
        e (((pullback.snd i g).stalkMap w).hom b) = Ideal.Quotient.mk _ b := by
  obtain ⟨I, ε, hε⟩ := (IsClosedImmersion.Spec_iff (R := CommRingCat.of R)).mp ‹IsClosedImmersion i›
  subst hε
  rw [WeilConjectures.CurveTrace.Nonreduced.quot_ker I ε]
  have hw : (𝟙 Z) ≫ g = g ≫ 𝟙 _ := by rw [Category.id_comp, Category.comp_id]
  have hw' : (ε.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫ 𝟙 _ =
      ε.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))) := by
    rw [Category.comp_id]
  exact quot_model g I
    ((pullbackSymmetry _ _).hom ≫ pullback.map g (ε.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      g (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))) (𝟙 Z) ε.hom (𝟙 _) hw.symm hw'.symm)
    (pullback.snd _ g)
    (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSymmetry_hom_comp_fst,
      Category.comp_id]) w

end WeilConjectures.CurveTrace.Nonreduced

end

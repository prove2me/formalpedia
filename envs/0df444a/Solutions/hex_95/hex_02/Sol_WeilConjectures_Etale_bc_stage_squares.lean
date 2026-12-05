-- Prove2me | solution 1 for WeilConjectures.Etale.bc_stage_squares
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:45.907924+00:00
-- url     : https://prove2.me/submissions/4d2e508a-6670-4a0b-bb5e-65986009663a

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bc_stage_squares`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale.RSSLtsq

theorem exists_bc {X T T₁ T₂ : Scheme.{0}} (f : X ⟶ T) (g₁ : T₁ ⟶ T) (v : T₂ ⟶ T₁)
    (g₂ : T₂ ⟶ T) (hg : g₂ = v ≫ g₁) :
    ∃ i : pullback f g₂ ⟶ pullback f g₁,
      IsPullback i (pullback.snd f g₂) (pullback.snd f g₁) v ∧
        i ≫ pullback.fst f g₁ = pullback.fst f g₂ := by
  subst hg
  exact ⟨pullback.lift (pullback.fst f (v ≫ g₁)) (pullback.snd f (v ≫ g₁) ≫ v)
      (by rw [pullback.condition, Category.assoc]),
    IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback f (v ≫ g₁))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g₁), pullback.lift_fst _ _ _⟩

end WeilConjectures.Etale.RSSLtsq

open WeilConjectures.Etale.RSSLtsq in
open WeilConjectures WeilConjectures.Etale in

/-- Cartesian squares between two base changes of an elementary fibration -/
theorem _root_.solution {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) {Bl BO : Type} [CommRing Bl]
    [CommRing BO] (φl : B →+* Bl) (φO : B →+* BO) (v : Spec (.of BO) ⟶ Spec (.of Bl))
    (hv : Spec.map (CommRingCat.ofHom φO) = v ≫ Spec.map (CommRingCat.ofHom φl)) :
    ∃ (iP : bcP D φO ⟶ bcP D φl) (iW : bcW D e φO ⟶ bcW D e φl)
      (iW₀ : bcW₀ D e j₀ φO ⟶ bcW₀ D e j₀ φl),
      IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) v ∧
      IsPullback iW (bcE D e φO) (bcE D e φl) iP ∧
      IsPullback iW₀ (bcJ₀ D e j₀ φO) (bcJ₀ D e j₀ φl) iW ∧
      iP ≫ pullback.fst D.f _ = pullback.fst D.f _ ∧
      iW ≫ pullback.fst e _ = pullback.fst e _ ∧
      iW₀ ≫ pullback.fst j₀ _ = pullback.fst j₀ _ := by
  obtain ⟨iP, hP, hPf⟩ := exists_bc D.f (Spec.map (CommRingCat.ofHom φl)) v _ hv
  obtain ⟨iW, hJ, hJf⟩ := exists_bc e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl))) iP _
    hPf.symm
  obtain ⟨iW₀, hA, hAf⟩ := exists_bc j₀
    (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl)))) iW _ hJf.symm
  exact ⟨iP, iW, iW₀, hP, hJ, hA, hPf, hJf, hAf⟩
end

end

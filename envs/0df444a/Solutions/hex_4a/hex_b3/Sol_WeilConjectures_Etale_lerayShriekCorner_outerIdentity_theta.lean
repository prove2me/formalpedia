-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_outerIdentity_theta
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:07:28.90662+00:00
-- url     : https://prove2.me/submissions/e54450e6-ecfe-4e3b-be5e-ec5f82ab40c3

import Mathlib
import Theorems.hex_b8.hex_da.Thm_WeilConjectures_Etale_lerayShriekCorner_outerIdentity_read
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_outerIdentity_theta`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem rj_tail {Y : Scheme.{0}} (f : Y ⟶ Y) (hf : f = 𝟙 Y) {A C : SmallEtaleAbelianSheaf Y} (T : A ⟶ C) :
    (smallEtalePushforwardId Y).inv.app A ≫ eqToHom (congrArg (fun g => (smallEtalePushforward g).obj A) hf.symm) ≫
      (smallEtalePushforward f).map T ≫ eqToHom (congrArg (fun g => (smallEtalePushforward g).obj C) hf) ≫
      (smallEtalePushforwardId Y).hom.app C = T := by
  subst hf
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    ← (smallEtalePushforwardId Y).inv.naturality_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem rjt_abs {𝒞 : Type*} [Category* 𝒞] {a b c d f g h : 𝒞} (E : a ⟶ b) (RT : b ⟶ c) (th : c ⟶ d)
    (q : d ⟶ f) (pi : f ⟶ g) (thR : b ⟶ h) (pT : h ⟶ d) (z : a ⟶ h) (rhs : a ⟶ g)
    (h7 : RT ≫ th = thR ≫ pT) (h5 : E ≫ thR = z) (ht : z ≫ pT ≫ q ≫ pi = rhs) :
    E ≫ RT ≫ th ≫ q ≫ pi = rhs := by
  rw [reassoc_of% h7, reassoc_of% h5, ht]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The $\theta$ block of the Leray corner with a clopen finite model of the identity -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P M : Scheme.{0}} (w : Y ⟶ Spec (.of K)) (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    (j : Y ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p] (hjp : j ≫ p = 𝟙 Y)
    [LocallyOfFiniteType (r ≫ w)] [LocallyOfFiniteType (p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K p) (h : i ≫ r = ((i ≫ r) ≫ j) ≫ p) (e : ℕ)
    (hd : ∀ s : Y, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)] (ν : ℕ)
    (Tν : (RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν) :
    (lerayShriekCorner w i r j p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (RfShriek.higher j p (2 * 0)).map Tν ≫
      (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app ((CurveTr.Dsh ℓ Y).obj ν) ≫
      eqToHom (congrArg (fun g => (smallEtalePushforward g).obj ((CurveTr.Dsh ℓ Y).obj ν)) hjp) ≫
      (smallEtalePushforwardId Y).hom.app ((CurveTr.Dsh ℓ Y).obj ν) =
    eqToHom (by rw [Nat.zero_add]; rfl) ≫ Tν := by
  have h5 := lerayShriekCorner_outerIdentity_read ℓ w i r hjp (⟨P, j, p, rfl⟩ : Model (j ≫ p)) hr hm h e hd hS ν
  have h7 := (openFiniteModelZeroIso j p (2 * 0) rfl).hom.naturality Tν
  refine rjt_abs _ _ _ _ _ _ _ _ _ h7 h5 ?_
  simp only [Category.assoc]
  rw [rj_tail (j ≫ p) hjp Tν]

end WeilConjectures.Etale
end

end

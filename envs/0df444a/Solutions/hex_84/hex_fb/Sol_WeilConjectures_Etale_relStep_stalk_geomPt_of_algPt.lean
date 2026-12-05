-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_geomPt_of_algPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:54.735259+00:00
-- url     : https://prove2.me/submissions/702b6c1f-ad88-4ca3-818e-b1c69b612427

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_f1.hex_b6.Thm_WeilConjectures_Etale_sheafFiber_geomPt_eq_zero_of_algPt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_geomPt_of_algPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

open WeilConjectures WeilConjectures.Etale in

/-- From vanishing at a finite stage to vanishing over the strict henselization -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (q ν : ℕ) (x : Spec (OSh s)) {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    [AlgebraicGeometry.Etale j₂]
    (H : (Scheme.pointSmallEtale (algPt (Spec (.of (OSh s))) x)).sheafFiber.map
      ((RfShriek.higher (bcE D e (algebraMap B (OSh s)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0) :
    (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
      ((bcHigher D e (algebraMap B (OSh s)) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by
  exact WeilConjectures.Etale.sheafFiber_geomPt_eq_zero_of_algPt x _ H
end

end

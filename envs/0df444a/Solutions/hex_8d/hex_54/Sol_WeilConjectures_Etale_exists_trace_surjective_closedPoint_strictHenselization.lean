-- Prove2me | solution 1 for WeilConjectures.Etale.exists_trace_surjective_closedPoint_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:53:04.965575+00:00
-- url     : https://prove2.me/submissions/72499aa8-ace0-4da1-a800-976adb0a5417

import Mathlib
import Theorems.hex_ff.hex_1a.Thm_WeilConjectures_Etale_exists_trace_surjective_closedPoint_loc

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_trace_surjective_closedPoint_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

open WeilConjectures WeilConjectures.Etale in

/-- A trace on the degree-two generator, surjective at the closed point -/
theorem _root_.solution (ℓ : ℕ)
    [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B)))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀)
    (hw₀ : IsClosed ({w₀} : Set W₀)) {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    ∃ τ : (bcHigher D e (algebraMap B (OSh s)) 2).obj
        (shriekGen ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) ν) ⟶
        const (Spec (OSh s)) (Lam.{0} ℓ ν),
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω)
        (_ : ∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s))
        {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j]
        [IsAffine U] (y : U), pullback.fst j₀ _ (j y) = w₀ →
        Function.Surjective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map
          ((bcHigher D e (algebraMap B (OSh s)) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j ν) ≫ τ)) := by
  exact WeilConjectures.Etale.exists_trace_surjective_closedPoint_loc
    ℓ K hℓ D e u hu hπ j₀ w₀ hw₀ s hws ν
end

end

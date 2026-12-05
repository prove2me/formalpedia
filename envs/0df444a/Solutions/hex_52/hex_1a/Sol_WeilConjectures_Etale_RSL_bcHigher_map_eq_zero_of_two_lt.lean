-- Prove2me | solution 1 for WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:40.723511+00:00
-- url     : https://prove2.me/submissions/0067d0d3-ea89-438a-aa06-d4cb2616213a

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing
import Theorems.hex_be.hex_11.Thm_WeilConjectures_Etale_HL_topologicalKrullDim_fiber_elemFib_le_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.P1Proper.ElemFib WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of $R^qf'_!$ for $q>2$ on a relative curve -/
theorem _root_.solution (ℓ : ℕ) {K : Type} [Field K]
    [PerfectField K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (φ : B →+* C) {F G : SmallEtaleAbelianSheaf (bcW D e φ)}
    (f : F ⟶ G) (hG : ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) (q : ℕ) (hq : 2 < q) :
    (bcHigher D e φ q).map f = 0 := by
  let _ : Algebra B C := φ.toAlgebra
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
  have hIdem : IsProper (D.bc C).f := by
    rw [← (D.bc C).fac]
    infer_instance
  have hE : IsOpenImmersion (bcE D e φ) :=
    inferInstanceAs (IsOpenImmersion (pullback.snd e (pullback.fst D.f _)))
  have hunit : IsUnit (ℓ : Γ(Spec (.of C), ⊤)) := by
    have hK : IsUnit (ℓ : K) := hℓ.isUnit
    have := hK.map ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.comp (algebraMap K C))
    simpa using this
  have hd : ∀ s : Spec (CommRingCat.of C),
      topologicalKrullDim ↥((bcE D e φ ≫ (D.bc C).f).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    intro s
    exact_mod_cast @WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one _ _ (D.bc C)
      _ (bcE D e φ) hE s
  have hv := @WeilConjectures.Etale.RfShriek.vanishing _ _ _ (bcE D e φ) hE (D.bc C).f _ hIdem K
    _ _ (locallyProjective_elemFib K (D.bc C)) 1 hd ℓ hunit G hG q (by omega)
  exact hv.eq_of_tgt _ _

end

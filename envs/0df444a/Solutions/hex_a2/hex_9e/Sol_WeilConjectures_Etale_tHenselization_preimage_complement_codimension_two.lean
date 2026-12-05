-- Prove2me | solution 1 for WeilConjectures.Etale.tHenselization_preimage_complement_codimension_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:24.539679+00:00
-- url     : https://prove2.me/submissions/af4311aa-3b3d-4dd5-b9af-dc87506c987a

import Mathlib
import Theorems.hex_53.hex_df.Thm_Algebra_ringKrullDim_atPrime_eq_add_fiber_of_flat
import Theorems.hex_8d.hex_88.Thm_PrimeSpectrum_height_ge_two_of_not_mem_open
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHenselization_preimage_complement_codimension_two`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- The preimage of $V$ in $\operatorname{Spec}A\{t\}$ has complement of codimension two -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A]
    [hNoetherian : IsNoetherianRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let B := THens A (maximalIdeal A)
    let q : Spec (.of B) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
    let U := q ⁻¹ᵁ V
    ((Set.univ : Set (Spec (.of B))) \ (U : Set (Spec (.of B)))) =
      q ⁻¹' ((Set.univ : Set (Spec (.of A))) \ (show Set (Spec (.of A)) from (V : Set (PrimeSpectrum A)))) ∧
    PrimeSpectrum.ComplementCodimAtLeastTwo U := by
  classical
  let B := THens A (maximalIdeal A)
  let φ : A →+* B := tBase A (maximalIdeal A)
  let q : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom φ)
  let U := q ⁻¹ᵁ V
  constructor
  · ext P
    rfl
  · intro P hP
    let hAlgebra : Algebra A B := φ.toAlgebra

    have hFlatMap : (algebraMap A B).Flat := by
      change (tBase A (maximalIdeal A)).Flat
      exact tBase_flat A (maximalIdeal A)
    have hFlat : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hFlatMap

    have hBNoetherian : IsNoetherianRing B :=
      WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization
        (tIdeal A (maximalIdeal A))
    let p : PrimeSpectrum A := PrimeSpectrum.comap φ P
    have hPrimeP : p.asIdeal.IsPrime := p.isPrime
    have hPrimeQ : P.asIdeal.IsPrime := P.isPrime
    have hpOutside : p ∉ V := by
      change q P ∉ V at hP
      change PrimeSpectrum.comap φ P ∉ V at hP
      exact hP
    have hpHeight : 2 ≤ p.asIdeal.height :=
      PrimeSpectrum.height_ge_two_of_not_mem_open V hV p hpOutside
    have hqp : P.asIdeal.comap (algebraMap A B) = p.asIdeal := rfl
    have hDim := (Algebra.ringKrullDim_atPrime_eq_add_fiber_of_flat
      A B p.asIdeal P.asIdeal hqp).2
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
        (Localization.AtPrime p.asIdeal),
      IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal
        (Localization.AtPrime P.asIdeal)] at hDim
    have hHeight : p.asIdeal.height ≤ P.asIdeal.height :=
      WithBot.coe_le_coe.mp hDim
    exact hpHeight.trans hHeight

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_affine_tower
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:39.422715+00:00
-- url     : https://prove2.me/submissions/27ebcf7a-7378-4655-9ce8-8596f1834c63

import Mathlib
import Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
import Theorems.hex_7d.hex_18.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_specTensor
import Theorems.hex_f8.hex_08.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_spec_overField
import Theorems.hex_98.hex_62.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_rationalTensor_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_affine_tower`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.affine_tower_comp WeilConjectures.Etale.TraceFlat.rational_section from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat
open private affine_tower_comp rational_section from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight

variable {K R S : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K R))
local notation "fg" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "one" => 𝟙 (Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre weights multiply along an affine tower -/
theorem _root_.solution (w : FibPt f a) :
    letI : IsFinite f := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    letI : IsFinite g := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    letI : IsFinite fg := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    fibreWeight fg one ⟨w.val, by
      rw [← affine_tower_comp (K := K) (R := R) (S := S), ← Category.assoc, w.property]
      exact rational_section⟩ =
      fibreWeight g one ⟨a, rational_section (K := K) (R := R)⟩ * fibreWeight f a w := by
  let : IsFinite f := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let : IsFinite g := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let : IsFinite fg := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let h := isPullback_fibreTensor R S K
  let q := (geometricLift f a w ≫ h.isoPullback.inv) default
  have ha : (a default).asIdeal = RingHom.ker (algebraMap R K) := by
    rw [Spec.map_apply]
    let z : Spec (.of K) := default
    change z.asIdeal.comap (algebraMap R K) = _
    have hz : (show PrimeSpectrum K from z).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    exact (congrArg (fun I : Ideal K ↦ I.comap (algebraMap R K)) hz).trans
      (RingHom.ker_eq_comap_bot _).symm
  have hb : PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight.toRingHom : S →+* K ⊗[R] S) q = w.val default := by
    let b := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : S →+* K ⊗[R] S))
    have h₁ : h.isoPullback.inv ≫ b = pullback.snd a f := h.isoPullback_inv_snd
    have h₂ : (geometricLift f a w ≫ h.isoPullback.inv) ≫ b = w.val :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ geometricLift f a w ≫ k) h₁).trans (geometricLift_snd f a w))
    exact congrArg (fun k : Spec (.of K) ⟶ Spec (.of S) ↦ k default) h₂
  have hs : Function.Surjective (algebraMap R K) := by
    intro x
    exact ⟨algebraMap K R x, by rw [← IsScalarTower.algebraMap_apply K R K]; rfl⟩
  have htotal := fibreWeight_spec_overField
    (K := K) (R := S) ⟨w.val, by
      rw [← affine_tower_comp (K := K) (R := R) (S := S), ← Category.assoc, w.property]
      exact rational_section⟩
  have hbase := fibreWeight_spec_overField (K := K) (R := R) ⟨a, rational_section⟩
  have hfibre := fibreWeight_specTensor R S K w
  have hlow := congrArg
    (fun z : PrimeSpectrum R ↦ Module.finrank K (Localization.AtPrime z.asIdeal))
    (show (a default : PrimeSpectrum R) = ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
      from PrimeSpectrum.ext ha)
  have hupp := congrArg
    (fun z : PrimeSpectrum S ↦ Module.finrank K (Localization.AtPrime z.asIdeal)) hb
  change fibreWeight fg one _ = fibreWeight g one _ * fibreWeight f a w
  exact htotal.symm.trans (hupp.symm.trans
    ((finrank_atPrime_rationalTensor_comp hs q.asIdeal).trans
      (congrArg₂ (· * ·) (hlow.symm.trans hbase) hfibre)))

end WeilConjectures.Etale.TraceFlat
end

end

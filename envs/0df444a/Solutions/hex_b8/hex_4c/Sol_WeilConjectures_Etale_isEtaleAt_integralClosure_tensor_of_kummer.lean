-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_kummer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:57.354636+00:00
-- url     : https://prove2.me/submissions/1e330ed6-adf2-4350-99a2-7f17de852dd7

import Mathlib
import Theorems.hex_f1.hex_a7.Thm_WeilConjectures_Etale_finite_etale_integralClosure_of_etale_over_kummer
import Theorems.hex_28.hex_da.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_formallyEtale_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_kummer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Étaleness of the normalization above a height one prime after a Kummer base change -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ)
    (Rπ E K L G : Type) [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away ϖ Rπ]
    [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E]
    [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n)
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) R E]
    (B₂ : Type) [CommRing B₂] [Algebra (THens A (maximalIdeal A)) B₂]
    (T : Type) [CommRing T] [Algebra B₂ T]
    [IsLocalization ((p.primeCompl.map (tBase A (maximalIdeal A))).map
      (algebraMap (THens A (maximalIdeal A)) B₂)) T]
    [Algebra (THens A (maximalIdeal A)) T] [IsScalarTower (THens A (maximalIdeal A)) B₂ T]
    [Algebra R T] [IsScalarTower (THens A (maximalIdeal A)) R T]
    [Algebra (AdjoinRoot f) T] [IsScalarTower R (AdjoinRoot f) T] [Algebra.Etale (AdjoinRoot f) T]
    (Q : Ideal (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E)))
      ((Algebra.algebraMapSubmonoid (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E))
        ((p.primeCompl.map (tBase A (maximalIdeal A))).map
          (algebraMap (THens A (maximalIdeal A)) B₂)) : Set _))) :
    Algebra.IsEtaleAt B₂ Q := by
  classical
  set H := THens A (maximalIdeal A)
  set M := (p.primeCompl.map (tBase A (maximalIdeal A))).map (algebraMap H B₂)
  set Y := B₂ ⊗[H] E
  let Yₘ := T ⊗[H] E

  let χ : Y →ₐ[H] Yₘ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom H B₂ T) (AlgHom.id H E)
  letI : Algebra Y Yₘ := χ.toRingHom.toAlgebra
  haveI : IsScalarTower B₂ Y Yₘ := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change algebraMap B₂ Yₘ b = χ (b ⊗ₜ[H] 1)
    rfl
  haveI hYloc : IsLocalization (Algebra.algebraMapSubmonoid Y M) Yₘ :=
    IsLocalization.tensorProduct_tensorProduct H E M T (by
      ext x
      change χ (1 ⊗ₜ x) = 1 ⊗ₜ x
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl)

  haveI : TensorProduct.CompatibleSMul H R T E :=
    IsLocalization.tensorProduct_compatibleSMul (R := H) (A := R)
      (p.primeCompl.map (tBase A (maximalIdeal A))) T E
  let e : T ⊗[R] E ≃ₐ[T] Yₘ := Algebra.TensorProduct.equivOfCompatibleSMul H R T T E
  letI : Algebra E Yₘ := (Algebra.TensorProduct.includeRight (R := H) (A := T) (B := E)).toRingHom.toAlgebra
  haveI : IsScalarTower R T Yₘ := inferInstance
  haveI : IsScalarTower R E Yₘ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R T r ⊗ₜ[H] (1 : E) = (1 : T) ⊗ₜ[H] algebraMap R E r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := E),
      TensorProduct.smul_tmul]
  haveI hpush : Algebra.IsPushout R T E Yₘ := by
    rw [Algebra.isPushout_iff]
    exact IsBaseChange.of_equiv e.toLinearEquiv fun x ↦ rfl
  obtain ⟨-, het⟩ := finite_etale_integralClosure_of_etale_over_kummer A p π hπ0 hπp hπ n hn R ϖ hϖ
    f hf Rπ E K L G hG T Yₘ
  exact isEtaleAt_integralClosure_of_formallyEtale_localization M (Rₘ := T) (Yₘ := Yₘ)
    (by haveI := het; infer_instance) Q hQ

end WeilConjectures.Etale
end

end

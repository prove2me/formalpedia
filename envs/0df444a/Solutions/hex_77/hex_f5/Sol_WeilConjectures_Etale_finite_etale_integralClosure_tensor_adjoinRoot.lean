-- Prove2me | solution 1 for WeilConjectures.Etale.finite_etale_integralClosure_tensor_adjoinRoot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:32.349829+00:00
-- url     : https://prove2.me/submissions/a235c2bd-df60-4919-b634-040e2f18ceae

import Mathlib
import Theorems.hex_a6.hex_df.Thm_WeilConjectures_Etale_etale_and_isIntegral_of_isPushout_away
import Theorems.hex_ab.hex_93.Thm_WeilConjectures_Etale_etale_of_isPushout
import Theorems.hex_73.hex_f5.Thm_WeilConjectures_Etale_finite_and_normal_integralClosure_of_flat
import Theorems.hex_8d.hex_6e.Thm_WeilConjectures_Etale_isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing
import Theorems.hex_01.hex_ef.Thm_WeilConjectures_Etale_isLocalization_away_and_isEtaleAt_integralClosure
import Theorems.hex_e9.hex_73.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_etale_integralClosure_tensor_adjoinRoot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- Abhyankar's lemma in the form used: adjoining an n-th root of π makes the normalization étale -/
theorem _root_.solution
    {R Rπ E K L G : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (π : R) (n : ℕ)
    (hn : IsUnit (n : R)) (p : R[X]) (hp : p = X ^ n - C π)
    [IsDomain (AdjoinRoot p)] [IsIntegrallyClosed (AdjoinRoot p)]
    (hreg : ∀ (m : Ideal (AdjoinRoot p)) [m.IsMaximal], AdjoinRoot.root p ∈ m →
      IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2)
    (hdvr : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], π ∈ 𝔭 → ¬ 𝔭.IsMaximal →
      IsDiscreteValuationRing (Localization.AtPrime 𝔭) ∧
        Irreducible (algebraMap R (Localization.AtPrime 𝔭) π))
    [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away π Rπ] [CommRing E] [IsDomain E]
    [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E] [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n) :
    Module.Finite (AdjoinRoot p) (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) ∧
      Algebra.Etale (AdjoinRoot p) (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) ∧
      IsLocalization.Away (algebraMap (AdjoinRoot p)
        (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) (AdjoinRoot.root p))
        (AdjoinRoot p ⊗[R] E) := by
  let R₁ := AdjoinRoot p
  let t : R₁ := AdjoinRoot.root p
  let E₁ := R₁ ⊗[R] E
  let B₁ := integralClosure R₁ E₁
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
    · exact h
  have hπt : algebraMap R R₁ π = t ^ n := by
    have h0 : AdjoinRoot.mk p (X ^ n - C π) = 0 := AdjoinRoot.mk_eq_zero.2 ⟨1, by rw [hp, mul_one]⟩
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    rw [AdjoinRoot.algebraMap_eq]; exact h0.symm
  have hmon : p.Monic := hp ▸ monic_X_pow_sub_C π hn0.ne'
  have : Module.Finite R R₁ := hmon.finite_adjoinRoot

  have hπ0 : π ≠ 0 := by
    rintro rfl
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Rπ) (0 : R)
    rw [map_zero, isUnit_zero_iff] at hu
    exact zero_ne_one (α := E) (by simpa using congrArg (algebraMap Rπ E) hu)
  have : IsDomain Rπ := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers π) Rπ
    (powers_le_nonZeroDivisors_of_noZeroDivisors hπ0)
  have hinj : Function.Injective (algebraMap Rπ E) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra hne
    have h1 := Module.IsTorsionFree.isSMulRegular (R := Rπ) (M := E) (IsRegular.of_ne_zero hne)
    apply one_ne_zero (α := E)
    apply h1
    show x • (1 : E) = x • 0
    rw [smul_zero, Algebra.smul_def, mul_one, hx]
  have ht0 : t ≠ 0 := by
    intro h
    apply hπ0
    apply AdjoinRoot.of.injective_of_degree_ne_zero (f := p)
    · rw [hp, degree_X_pow_sub_C hn0]; exact_mod_cast hn0.ne'
    · rw [map_zero, ← AdjoinRoot.algebraMap_eq, hπt, h, zero_pow hn0.ne']

  let _ : Algebra E E₁ := Algebra.TensorProduct.rightAlgebra
  have tREE₁ : IsScalarTower R E E₁ := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R E₁ r = (1 : R₁) ⊗ₜ algebraMap R E r
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hπE : IsUnit (algebraMap R E π) := by
    rw [IsScalarTower.algebraMap_apply R Rπ E]
    exact (IsLocalization.Away.algebraMap_isUnit π).map _
  have htE : IsUnit (algebraMap R₁ E₁ t) := by
    have h : IsUnit (algebraMap R₁ E₁ t ^ n) := by
      rw [← map_pow, ← hπt, ← IsScalarTower.algebraMap_apply R R₁ E₁,
        IsScalarTower.algebraMap_apply R E E₁]
      exact hπE.map _
    exact (isUnit_pow_iff hn0.ne').1 h
  let Rf := Localization.Away t
  let _ : Algebra Rf E₁ := (IsLocalization.Away.lift t htE).toAlgebra
  have tR₁RfE₁ : IsScalarTower R₁ Rf E₁ := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq _ x).symm
  have hπRf : IsUnit (algebraMap R Rf π) := by
    rw [IsScalarTower.algebraMap_apply R R₁ Rf, hπt, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit t).pow n
  let _ : Algebra Rπ Rf := (IsLocalization.Away.lift π hπRf).toAlgebra
  have tRRπRf : IsScalarTower R Rπ Rf := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq _ r).symm
  let _ : Algebra Rπ E₁ := ((algebraMap E E₁).comp (algebraMap Rπ E)).toAlgebra
  have tRπEE₁ : IsScalarTower Rπ E E₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tRRπE₁ : IsScalarTower R Rπ E₁ := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R E₁ r = algebraMap E E₁ (algebraMap Rπ E (algebraMap R Rπ r))
    rw [← IsScalarTower.algebraMap_apply R Rπ E, ← IsScalarTower.algebraMap_apply R E E₁]
  have tRRfE₁ : IsScalarTower R Rf E₁ := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R R₁ E₁, IsScalarTower.algebraMap_apply R₁ Rf E₁,
      ← IsScalarTower.algebraMap_apply R R₁ Rf]
  have tRπRfE₁ : IsScalarTower Rπ Rf E₁ := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers π) (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply R Rπ Rf, ← IsScalarTower.algebraMap_apply R Rf E₁,
      ← IsScalarTower.algebraMap_apply R Rπ E₁]
  have hpushE : Algebra.IsPushout R E R₁ E₁ := TensorProduct.isPushout'
  obtain ⟨hEt, hInt⟩ := etale_and_isIntegral_of_isPushout_away (Rπ := Rπ) (Rf := Rf) (E := E)
    (E₁ := E₁) π t n hn0 hπt

  obtain ⟨hloc, hetOut⟩ := isLocalization_away_and_isEtaleAt_integralClosure (R := R₁) (Rf := Rf)
    (D := E₁) t

  have htle : Submonoid.powers t ≤ nonZeroDivisors R₁ := powers_le_nonZeroDivisors_of_noZeroDivisors ht0
  have : IsDomain Rf := IsLocalization.isDomain_of_le_nonZeroDivisors Rf htle
  have : IsIntegrallyClosed Rf := isIntegrallyClosed_of_isLocalization Rf (Submonoid.powers t) htle
  have : Module.Flat R₁ Rf := IsLocalization.flat Rf (Submonoid.powers t)
  have : Module.Flat R₁ E₁ := Module.Flat.trans R₁ Rf E₁
  have hnormE : ∀ (Q : Ideal E₁) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) :=
    fun Q _ => Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime Rf E₁ Q
      (Localization.AtPrime Q)
  let K₁ := FractionRing R₁
  let F := K₁ ⊗[R₁] E₁
  let _ : Algebra E₁ F := Algebra.TensorProduct.rightAlgebra
  have hlocF : IsLocalization (Algebra.algebraMapSubmonoid E₁ (nonZeroDivisors R₁)) F :=
    IsLocalization.tensorRight (S := E₁) (A := K₁) (nonZeroDivisors R₁)
  have tR₁E₁F : IsScalarTower R₁ E₁ F := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap R₁ K₁ x ⊗ₜ 1 = 1 ⊗ₜ algebraMap R₁ E₁ x
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul x
  let _ : Algebra Rf K₁ := IsLocalization.localizationAlgebraOfSubmonoidLe Rf K₁
    (Submonoid.powers t) (nonZeroDivisors R₁) htle
  have tR₁RfK₁ : IsScalarTower R₁ Rf K₁ := IsLocalization.localization_isScalarTower_of_submonoid_le
    Rf K₁ (Submonoid.powers t) (nonZeroDivisors R₁) htle
  have tRfK₁F : IsScalarTower Rf K₁ F := inferInstance
  have tRfE₁F : IsScalarTower Rf E₁ F := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply R₁ Rf E₁, ← IsScalarTower.algebraMap_apply R₁ E₁ F,
      IsScalarTower.algebraMap_apply Rf K₁ F, ← IsScalarTower.algebraMap_apply R₁ Rf K₁,
      ← IsScalarTower.algebraMap_apply R₁ K₁ F]
  have hlocE₁ : IsLocalization (Algebra.algebraMapSubmonoid E₁ (Submonoid.powers t)) E₁ := by
    refine IsLocalization.self ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (IsUnit.mem_submonoid_iff _).2 (by simpa using htE.pow k)
  have hpush0 : Algebra.IsPushout R₁ Rf E₁ E₁ :=
    ((Algebra.isLocalization_iff_isPushout (Submonoid.powers t) Rf (T := E₁) (B := E₁)).1
      hlocE₁).symm
  have hpushF : Algebra.IsPushout Rf K₁ E₁ F :=
    (Algebra.IsPushout.comp_iff R₁ Rf E₁ (T := K₁) (S' := E₁) (T' := F)).1 TensorProduct.isPushout
  have : Algebra.Etale K₁ F := etale_of_isPushout (R := Rf) (S := K₁) (R' := E₁) (S' := F)
  obtain ⟨hfin, hnormB⟩ := finite_and_normal_integralClosure_of_flat (R := R₁) K₁ (D := E₁)
    hnormE F

  have : Module.IsTorsionFree R₁ B₁ := ⟨fun r hr x y h => Subtype.ext
    (Module.IsTorsionFree.isSMulRegular (M := E₁) hr (congrArg Subtype.val h))⟩
  have : Algebra.FinitePresentation R₁ B₁ :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.IsIntegral R R₁ := inferInstance

  have hunr : ∀ (m : Ideal R₁) [m.IsMaximal] (Q : Ideal B₁) [Q.IsPrime],
      Q.comap (algebraMap R₁ B₁) ≤ m → Q.comap (algebraMap R₁ B₁) ≠ m →
        Algebra.IsUnramifiedAt R₁ Q := by
    intro m hm Q _ hle hne
    by_cases htQ : algebraMap R₁ B₁ t ∈ Q
    · have h𝔮 : ¬ (Q.comap (algebraMap R₁ B₁)).IsMaximal := fun h => hne (h.eq_of_le hm.ne_top hle)
      let 𝔭 : Ideal R := (Q.comap (algebraMap R₁ B₁)).comap (algebraMap R R₁)
      have h𝔭 : ¬ 𝔭.IsMaximal := fun h =>
        h𝔮 (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ h)
      have hπ𝔭 : π ∈ 𝔭 := by
        show algebraMap R₁ B₁ (algebraMap R R₁ π) ∈ Q
        rw [hπt, map_pow]
        exact Ideal.pow_mem_of_mem _ htQ n hn0
      obtain ⟨hD, hirr⟩ := hdvr 𝔭 hπ𝔭 h𝔭
      exact isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR (K := K) (L := L) π hinj G n
        hG hn p hp Q 𝔭 rfl hirr
    · have := hetOut Q htQ
      infer_instance

  have hall : ∀ (Q : Ideal B₁) [Q.IsPrime], Algebra.IsEtaleAt R₁ Q := by
    intro Q _
    by_cases htQ : algebraMap R₁ B₁ t ∈ Q
    · obtain ⟨M', hM', hQM'⟩ := Ideal.exists_le_maximal Q (Ideal.IsPrime.ne_top ‹_›)
      let m := M'.comap (algebraMap R₁ B₁)
      have : m.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M'
      obtain ⟨hreg1, hdim⟩ := hreg m (hQM' htQ)
      have hM'et : Algebra.IsEtaleAt R₁ M' :=
        isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing hnormB m hdim (hunr m) M' rfl
      obtain ⟨f, hfM', hf⟩ := Algebra.exists_etale_of_isEtaleAt (R := R₁) M'
      have hsub := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := R₁) (f := f)).2 hf
      exact hsub (show (⟨Q, ‹_›⟩ : PrimeSpectrum B₁) ∈ PrimeSpectrum.basicOpen f from
        fun h => hfM' (hQM' h))
    · exact hetOut Q htQ
  have hEtB : Algebra.Etale R₁ B₁ :=
    Algebra.etaleLocus_eq_univ_iff_etale.1 (Set.eq_univ_of_forall fun P => hall P.asIdeal)
  exact ⟨hfin, hEtB, hloc⟩

end WeilConjectures.Etale

end

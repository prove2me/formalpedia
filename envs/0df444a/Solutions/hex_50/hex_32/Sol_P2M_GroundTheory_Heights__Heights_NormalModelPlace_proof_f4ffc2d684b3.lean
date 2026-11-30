-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_proof_f4ffc2d684b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:49:22.874128+00:00
-- url     : https://prove2.me/submissions/3761bc71-c80b-49f6-a62f-3cb02c14dc87

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Theorems.hex_06.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6
import Theorems.hex_f8.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_algebraMap_ae95b253b532
import Theorems.hex_02.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d
import Theorems.hex_a3.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e
import Theorems.hex_11.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_algebraMap_pointLocalRing_eq_zero_iff_3992dedce5da
import Theorems.hex_41.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_injective_54e3d085a766
import Theorems.hex_85.hex_75.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608
import Theorems.hex_c6.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isIntegrallyClosed_pointLocalRing_1a69f6c56d59
import Theorems.hex_51.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_isUnit_algebraMap_pointLocalRing_0914499906a4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
set_option hygiene false in
local notation "𝒜" => MvPolynomial (Fin n) ℂ
set_option hygiene false in
local notation "ℬ" => MvPolynomial (Fin n ⊕ Fin M.m) ℂ
set_option hygiene false in
local notation "𝒪" => curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒪̄" => curveNormalisation J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒯" => pointLocalRing M.ideal w
set_option hygiene false in
local notation "𝒦" => FractionRing (curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w))
set_option hygiene false in
local notation "ℱ" => FractionRing (pointLocalRing M.ideal w)
set_option hygiene false in
local notation "𝔏" => Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace NormalModelPlace
theorem _root_.solution : NormalModelPlace.Statement := by
  intro n J q M w hJ hw hwq
  subst hwq
  have := isPrime_map_curve M w hJ hw
  have := isPrime_map_normalModel M w hw
  have : IsDomain 𝒪 := Ideal.Quotient.isDomain _
  have : IsDomain 𝒯 := Ideal.Quotient.isDomain _
  have : IsLocalRing 𝒪 := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalRing 𝒯 := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have := isIntegrallyClosed_pointLocalRing M w hw
  have hg_alg := curveToPoint_algebraMap M w
  have hg_inj := curveToPoint_injective M w hw

  have hg_loc : (IsLocalRing.maximalIdeal 𝒯).comap (curveToPoint M w) = IsLocalRing.maximalIdeal 𝒪 := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal
      (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) ?_
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => (IsLocalRing.mem_maximalIdeal _).1 hx (isUnit_of_isUnit_curveToPoint M w hw x h)

  have hι : Function.Injective (algebraMap 𝒯 ℱ) := IsFractionRing.injective _ _
  have hιg : Function.Injective ((algebraMap 𝒯 ℱ).comp (curveToPoint M w)) := hι.comp hg_inj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒦 →+* ℱ, ∀ x, ψ (algebraMap 𝒪 𝒦 x) = algebraMap 𝒯 ℱ (curveToPoint M w x) :=
    ⟨IsFractionRing.lift hιg, IsFractionRing.lift_algebraMap hιg⟩
  have hψinj : Function.Injective ψ := ψ.injective
  have hcomp : (algebraMap 𝒯 ℱ).comp (curveToPoint M w) = ψ.comp (algebraMap 𝒪 𝒦) :=
    RingHom.ext fun x => (hψ x).symm
  obtain ⟨val, hval_inj, hval_alg, hval_int, hval_surj⟩ : ∃ val : 𝒪̄ →+* 𝒦, Function.Injective val ∧
      (∀ x, val (algebraMap 𝒪 𝒪̄ x) = algebraMap 𝒪 𝒦 x) ∧ (∀ x, IsIntegral 𝒪 (val x)) ∧
      (∀ k, IsIntegral 𝒪 k → ∃ x, val x = k) :=
    ⟨(integralClosure 𝒪 𝒦).val.toRingHom, Subtype.val_injective, fun _ => rfl,
      fun x => (mem_integralClosure_iff _ _).1 (Subtype.prop x),
      fun k hk => ⟨(⟨k, (mem_integralClosure_iff _ _).2 hk⟩ : integralClosure 𝒪 𝒦), rfl⟩⟩

  have hint : ∀ k : 𝒦, IsIntegral 𝒪 k → ∃ t : 𝒯, algebraMap 𝒯 ℱ t = ψ k := by
    rintro k ⟨p, hpm, hp⟩
    refine (IsIntegrallyClosed.isIntegral_iff (R := 𝒯) (K := ℱ)).1 ⟨p.map (curveToPoint M w), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒪̄ →+* 𝒯, ∀ x, algebraMap 𝒯 ℱ (φ x) = ψ (val x) := by
    have hr : ∀ x, (ψ.comp val) x ∈ (algebraMap 𝒯 ℱ).range := fun x => hint _ (hval_int x)
    let e := RingEquiv.ofBijective (algebraMap 𝒯 ℱ).rangeRestrict
      ⟨fun a b h => hι (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
    refine ⟨e.symm.toRingHom.comp ((ψ.comp val).codRestrict _ hr), fun x => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ((ψ.comp val).codRestrict _ hr x))
  have hφinj : Function.Injective φ := fun a b h => hval_inj (hψinj (by rw [← hφ, ← hφ, h]))
  have hφg : ∀ x, φ (algebraMap 𝒪 𝒪̄ x) = curveToPoint M w x := fun x => hι (by rw [hφ, hval_alg, hψ])
  have : IsDomain 𝒪̄ := hφinj.isDomain φ
  have : Algebra.IsIntegral 𝒪 𝒪̄ := inferInstanceAs (Algebra.IsIntegral 𝒪 (integralClosure 𝒪 𝒦))

  obtain ⟨P, hP⟩ : ∃ P : Ideal 𝒪̄, P = (IsLocalRing.maximalIdeal 𝒯).comap φ := ⟨_, rfl⟩
  have : P.IsPrime := by rw [hP]; exact Ideal.comap_isPrime _ _
  have hPmem : ∀ x, x ∈ P ↔ φ x ∈ IsLocalRing.maximalIdeal 𝒯 := fun x => by rw [hP, Ideal.mem_comap]
  have hPmax : P.IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝒪) P ?_
    rw [hP, Ideal.comap_comap, show φ.comp (algebraMap 𝒪 𝒪̄) = curveToPoint M w from RingHom.ext hφg, hg_loc]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hunits : ∀ y : P.primeCompl, IsUnit (φ y) := fun y => by
    by_contra h
    exact y.2 ((hPmem _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))

  have hY : ∀ i, ∃ y : 𝒪̄, φ y = algebraMap ℬ 𝒯 (X (Sum.inr i)) := by
    intro i
    obtain ⟨a, b, hb, hab⟩ := M.birational i
    obtain ⟨p, hpm, hp⟩ := M.integral i
    have hrel : algebraMap ℬ 𝒯 (rename Sum.inl b) * algebraMap ℬ 𝒯 (X (Sum.inr i)) =
        algebraMap ℬ 𝒯 (rename Sum.inl a) := by
      rw [← sub_eq_zero, ← map_mul, ← map_sub]
      exact (algebraMap_pointLocalRing_eq_zero_iff M w hw _).2 hab
    have hb0 : algebraMap 𝒯 ℱ (algebraMap ℬ 𝒯 (rename Sum.inl b)) ≠ 0 := by
      rw [map_ne_zero_iff _ hι]
      intro h
      exact hb (by rw [← M.comap_eq]; exact (algebraMap_pointLocalRing_eq_zero_iff M w hw _).1 h)
    have hk : ψ (algebraMap 𝒪 𝒦 (algebraMap 𝒜 𝒪 a) / algebraMap 𝒪 𝒦 (algebraMap 𝒜 𝒪 b)) =
        algebraMap 𝒯 ℱ (algebraMap ℬ 𝒯 (X (Sum.inr i))) := by
      rw [map_div₀, hψ, hψ, hg_alg, hg_alg]
      refine (eq_div_of_mul_eq hb0 ?_).symm
      rw [← map_mul, mul_comm, hrel]
    have hkint : IsIntegral 𝒪 (algebraMap 𝒪 𝒦 (algebraMap 𝒜 𝒪 a) / algebraMap 𝒪 𝒦 (algebraMap 𝒜 𝒪 b)) := by
      refine ⟨p.map (algebraMap 𝒜 𝒪), hpm.map _, hψinj ?_⟩
      have h1 : (ψ.comp (algebraMap 𝒪 𝒦)).comp (algebraMap 𝒜 𝒪) =
          (algebraMap 𝒯 ℱ).comp ((algebraMap ℬ 𝒯).comp (rename Sum.inl : 𝒜 →ₐ[ℂ] ℬ).toRingHom) :=
        RingHom.ext fun f => by simp [hψ, hg_alg]
      have h2 : algebraMap 𝒯 ℱ (algebraMap ℬ 𝒯 (p.eval₂ (rename Sum.inl : 𝒜 →ₐ[ℂ] ℬ).toRingHom (X (Sum.inr i)))) =
          p.eval₂ ((algebraMap 𝒯 ℱ).comp ((algebraMap ℬ 𝒯).comp (rename Sum.inl : 𝒜 →ₐ[ℂ] ℬ).toRingHom))
            (algebraMap 𝒯 ℱ (algebraMap ℬ 𝒯 (X (Sum.inr i)))) := by
        rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hk, h1, ← h2,
        (algebraMap_pointLocalRing_eq_zero_iff M w hw _).2 hp, map_zero]
    obtain ⟨y, hy⟩ := hval_surj _ hkint
    exact ⟨y, hι (by rw [hφ, hy, hk])⟩

  obtain ⟨χ, hχ⟩ : ∃ χ : ℬ →+* 𝒪̄, ∀ b, φ (χ b) = algebraMap ℬ 𝒯 b := by
    choose y hy using hY
    refine ⟨eval₂Hom ((algebraMap 𝒪 𝒪̄).comp ((algebraMap 𝒜 𝒪).comp C))
      (Sum.elim (fun j => algebraMap 𝒪 𝒪̄ (algebraMap 𝒜 𝒪 (X j))) y), fun b => ?_⟩
    have h : φ.comp (eval₂Hom ((algebraMap 𝒪 𝒪̄).comp ((algebraMap 𝒜 𝒪).comp C))
        (Sum.elim (fun j => algebraMap 𝒪 𝒪̄ (algebraMap 𝒜 𝒪 (X j))) y)) = algebraMap ℬ 𝒯 := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
      · simp only [RingHom.comp_apply, eval₂Hom_C, hφg, hg_alg, rename_C]
      · rcases v with j | i
        · simp only [RingHom.comp_apply, eval₂Hom_X', Sum.elim_inl, hφg, hg_alg, rename_X]
        · simp only [RingHom.comp_apply, eval₂Hom_X', Sum.elim_inr, hy]
    exact RingHom.congr_fun h b

  have hΦ : ∀ x, IsLocalization.lift hunits (algebraMap 𝒪̄ (Localization.AtPrime P) x) = φ x :=
    IsLocalization.lift_eq hunits
  have hΦinj : Function.Injective (IsLocalization.lift (S := Localization.AtPrime P) hunits) := by
    refine (IsLocalization.lift_injective_iff (M := P.primeCompl) (S := Localization.AtPrime P) (hg := hunits)).2
      fun x y => ⟨fun h => congrArg φ ?_, fun h => congrArg _ (hφinj h)⟩
    exact IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P) h
  have hΦsurj : Function.Surjective (IsLocalization.lift (S := Localization.AtPrime P) hunits) := by
    intro t
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker (eval w : ℬ →+* ℂ)).primeCompl z
    dsimp only
    have hs : χ s ∈ P.primeCompl := fun h => (IsLocalRing.mem_maximalIdeal _).1 ((hPmem _).1 h) (by
      rw [hχ]
      exact isUnit_algebraMap_pointLocalRing _ _ _ fun h0 => (Ideal.mem_primeCompl_iff.1 s.2) (RingHom.mem_ker.2 h0))
    refine ⟨IsLocalization.mk' (Localization.AtPrime P) (χ b) ⟨χ s, hs⟩, ?_⟩
    refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
    rw [hχ, hχ]
    change Ideal.Quotient.mk (M.ideal.map (algebraMap ℬ 𝔏)) (algebraMap ℬ 𝔏 b) =
      Ideal.Quotient.mk (M.ideal.map (algebraMap ℬ 𝔏)) (algebraMap ℬ 𝔏 (s : ℬ)) *
        Ideal.Quotient.mk (M.ideal.map (algebraMap ℬ 𝔏)) (IsLocalization.mk' 𝔏 b s)
    rw [← map_mul, IsLocalization.mk'_spec']

  refine ⟨⟨P, hPmax⟩, fun f => ?_⟩
  refine (ord_eq_of_ringEquiv (RingEquiv.ofBijective _ ⟨hΦinj, hΦsurj⟩) _).trans ?_
  congr 1
  change IsLocalization.lift hunits (algebraMap 𝒪̄ (Localization.AtPrime P) (algebraMap 𝒪 𝒪̄ (algebraMap 𝒜 𝒪 f))) = _
  rw [hΦ, hφg, hg_alg]
end NormalModelPlace
end GroundTheory.Heights₂.Heights

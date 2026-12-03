-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel2a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:40.268769+00:00
-- url     : https://prove2.me/submissions/8c7dc90c-901a-4228-aedb-1ca1296bd89e

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
import Theorems.hex_3f.hex_0c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamLevel2aProof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_ramified_level1 {h : Poly3 K}
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel1.{u}).specSupportVanishes_ramified_level1 D ha₀ fs

private lemma ramified_level2_irred_openQ1 {E₁ : Type u} [Field E₁]
    {h g : Poly3 K} {R'' : Type u} [CommRing R''] [Algebra K R''] (D'' : RamifiedPoly3Data K R'' h)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hker_qP : RingHom.ker qP = Ideal.span {p})
    (hh0 : h.map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))) ≠ 0)
    (D₁ Q₁ : Poly3 K) (N : ℕ)
    (c₃ c₄ c₅ : Poly1 K) (W₃ W₄ : Poly3 K) (U₃ U₄ : Fin 1 → Poly3 K) (U₅ V₅ : Poly2 K)
    (hc₃_eq : Polynomial.C (Polynomial.C c₃) * g = W₃ * Polynomial.C P + U₃ 0 * D₁)
    (hc₄_eq : Polynomial.C (Polynomial.C c₄) * (D₁ * Q₁) ^ N = W₄ * Polynomial.C P + U₄ 0 * h)
    (hc₅_eq : Polynomial.C c₅ = U₅ * P + V₅ * P.derivative)
    (hQ₁_u : IsUnit (D''.φ Q₁))
    (hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))))
    (hc₃_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₃))))
    (hc₄_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₄))))
    (hc₅_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₅)))) :
    SpecSupportVanishes K R'' ![D''.φ (Polynomial.C P), D''.φ g, D''.ψ CyclicAffine3.uGen] 4 := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀ (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  have hcont_dvd : P.content ∣ c₀ := hPlc ▸ Polynomial.content_dvd_coeff P.natDegree
  have hcont_u : IsUnit (D''.φ (Polynomial.C (Polynomial.C P.content))) := by
    obtain ⟨w, hw⟩ := hcont_dvd
    have h1 : D''.φ (Polynomial.C (Polynomial.C c₀)) =
        D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C (Polynomial.C w)) := by
      have h0 := congrArg (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.C_mul, map_mul] using h0
    rw [h1] at hc₀_u''
    exact isUnit_of_mul_isUnit_left hc₀_u''
  have hP_fact : D''.φ (Polynomial.C P) =
      D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart) := by
    have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) (Polynomial.eq_C_content_mul_primPart P)
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.C_mul, map_mul] using h0
  have hc₃_D'' : D''.φ (Polynomial.C (Polynomial.C c₃)) * D''.φ g =
      D''.φ W₃ * D''.φ (Polynomial.C P) + D''.φ (U₃ 0) * D''.φ D₁ := by
    have h0 := congrArg D''.φ hc₃_eq; simpa only [map_add, map_mul] using h0
  have hc₄_D'' : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N =
      D''.φ W₄ * D''.φ (Polynomial.C P) + D''.φ (U₄ 0) * D''.φ h := by
    have h0 := congrArg D''.φ hc₄_eq; simpa only [map_add, map_mul, map_pow] using h0
  have hzl : ∀ p : PrimeSpectrum R'',
      (∀ k : Fin 2, ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
      (∀ k : Fin 3, ![D''.φ (Polynomial.C P), D''.φ g, D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h2 k
      have hP_in : D''.φ (Polynomial.C P) ∈ p.asIdeal := by
        rw [hP_fact]; exact p.asIdeal.mul_mem_left _ (h2 0)
      fin_cases k
      · exact hP_in
      · have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h2 1)
        have hmul : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
          rw [hc₄_D'']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hP_in)
            (p.asIdeal.mul_mem_left _ hh_in)
        have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₄_u'')
        have hD₁_in : D''.φ D₁ ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
        have hg_mul : D''.φ (Polynomial.C (Polynomial.C c₃)) * D''.φ g ∈ p.asIdeal := by
          rw [hc₃_D'']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hP_in)
            (p.asIdeal.mul_mem_left _ hD₁_in)
        exact (p.isPrime.mem_or_mem hg_mul).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₃_u'')
      · exact h2 1
    · intro h3 k; fin_cases k
      · have hm : D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart) ∈
            p.asIdeal := by rw [← hP_fact]; exact h3 0
        exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hcont_u)
      · exact h3 2
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  have hP'_fact : P.derivative = Polynomial.C P.content * P.primPart.derivative := by
    conv_lhs => rw [Polynomial.eq_C_content_mul_primPart P]
    rw [Polynomial.derivative_C_mul]
  have hcov_P' : (1 : R'') ∈
      Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) ⊔
      Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart.derivative)]) := by
    have hc₅_D'' : D''.φ (Polynomial.C (Polynomial.C c₅)) =
        (D''.φ (Polynomial.C U₅) * D''.φ (Polynomial.C (Polynomial.C P.content))) *
          D''.φ (Polynomial.C P.primPart) +
        (D''.φ (Polynomial.C V₅) * D''.φ (Polynomial.C (Polynomial.C P.content))) *
          D''.φ (Polynomial.C P.primPart.derivative) := by
      have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hc₅_eq
      have h1 : D''.φ (Polynomial.C (Polynomial.C c₅)) =
          D''.φ (Polynomial.C U₅) * D''.φ (Polynomial.C P) +
          D''.φ (Polynomial.C V₅) * D''.φ (Polynomial.C P.derivative) := by
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
      have h2 : D''.φ (Polynomial.C P.derivative) =
          D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart.derivative) := by
        have h0' := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP'_fact
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_mul, map_mul] using h0'
      rw [h1, hP_fact, h2, ← mul_assoc, ← mul_assoc]
    have hc₅_in : D''.φ (Polynomial.C (Polynomial.C c₅)) ∈
        Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) ⊔
        Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart.derivative)]) := by
      rw [hc₅_D'']
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
    exact Ideal.eq_top_of_isUnit_mem _ hc₅_in hc₅_u'' ▸ Submodule.mem_top
  refine SpecSupportVanishes.of_cover ![D''.φ (Polynomial.C P.primPart.derivative)]
    hcov_P' fun l => ?_
  fin_cases l
  change SpecSupportVanishes K (Localization.Away (D''.φ (Polynomial.C P.primPart.derivative)))
    (awayMap (D''.φ (Polynomial.C P.primPart.derivative)) ∘
      ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) 4
  let D''' := D''.localization_away (D''.φ (Polynomial.C P.primPart.derivative))
  have hP'_u : IsUnit (D'''.φ (Polynomial.C P.primPart.derivative)) :=
    IsLocalization.Away.algebraMap_isUnit (D''.φ (Polynomial.C P.primPart.derivative))
  have hPprim_ne : P.primPart ≠ 0 := (Polynomial.isPrimitive_primPart P).ne_zero
  have hPprim_irr : Irreducible P.primPart := by
    have _ : IsFractionRing K[X] F₀ :=
      inferInstanceAs (IsFractionRing (Poly1 K) (FractionRing (Poly1 K)))
    rw [(Polynomial.isPrimitive_primPart P).irreducible_iff_irreducible_map_fraction_map (K := F₀)]
    have hcont_ne : P.content ≠ 0 := fun h0 => hc₀ (zero_dvd_iff.mp (h0 ▸ hcont_dvd))
    have hcontF : ι₀ P.content ≠ 0 := fun h0 => hcont_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hmap_eq : P.primPart.map ι₀ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by
      have h1 : Polynomial.C (ι₀ P.content) * P.primPart.map ι₀ = Polynomial.C (ι₀ c₀) * p := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart P, hPmap]
      calc P.primPart.map ι₀ = Polynomial.C (ι₀ P.content)⁻¹ *
            (Polynomial.C (ι₀ P.content) * P.primPart.map ι₀) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcontF, map_one, one_mul]
        _ = Polynomial.C (ι₀ P.content)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by rw [h1]
        _ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by rw [Polynomial.C_mul, mul_assoc]
    rw [hmap_eq]
    have huC : IsUnit (Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hcontF) hc₀F))
    exact (associated_unit_mul_left p _ huC).symm.irreducible hp_irr
  have hPprim_prime : Prime (Polynomial.C P.primPart : Poly3 K) :=
    prime_C_of_irreducible hPprim_irr
  have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, Polynomial.map_zero])
  have hPprim_ndvd : ¬(Polynomial.C P.primPart ∣ h) := fun ⟨w, hw⟩ => by
    have hcont_ne : P.content ≠ 0 := fun h0 => hc₀ (zero_dvd_iff.mp (h0 ▸ hcont_dvd))
    have hcontF : ι₀ P.content ≠ 0 := fun h0 => hcont_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hpi0_prim : π₀ P.primPart = 0 := by
      have h1 : P.primPart.map ι₀ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by
        have h2 : Polynomial.C (ι₀ P.content) * P.primPart.map ι₀ = Polynomial.C (ι₀ c₀) * p := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart P, hPmap]
        calc P.primPart.map ι₀ = Polynomial.C (ι₀ P.content)⁻¹ *
              (Polynomial.C (ι₀ P.content) * P.primPart.map ι₀) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcontF, map_one, one_mul]
          _ = Polynomial.C (ι₀ P.content)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by rw [h2]
          _ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by rw [Polynomial.C_mul, mul_assoc]
      change qP (P.primPart.map ι₀) = 0
      rw [h1, map_mul]
      have hp0 : qP p = 0 := by rw [← RingHom.mem_ker, hker_qP]; exact Ideal.subset_span rfl
      rw [hp0, mul_zero]
    exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, hpi0_prim, map_zero, zero_mul])
  have hfun : (awayMap (D''.φ (Polynomial.C P.primPart.derivative)) ∘
      ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) =
      ![D'''.φ (Polynomial.C P.primPart), D'''.ψ CyclicAffine3.uGen] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact D'''.vanish_y1_u hPprim_ne hh_ne
    (isRelPrime_of_prime_not_dvd hPprim_prime hPprim_ndvd) hP'_u

lemma ramified_level2_strat_closed {h : Poly3 K}
    {S : Type u} [CommRing S] [Algebra K S] (DS : RamifiedPoly3Data K S h)
    (P : Poly2 K) (g : Poly3 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
        (DS.φ (Polynomial.C (Polynomial.C c)))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin 4, (finCons (DS.φ (Polynomial.C (Polynomial.C c)))
        (finCons (DS.ψ CyclicAffine3.uGen) (DS.φ ∘ ![Polynomial.C P, g]))) k ∈ p.asIdeal) ↔
      (∀ k : Fin 4, (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
        (DS.φ (Polynomial.C (Polynomial.C c)))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k; fin_cases k
      · exact h 2
      · exact h 3
      · exact h 1
      · exact h 0
    · intro h k; fin_cases k
      · exact h 3
      · exact h 2
      · exact h 0
      · exact h 1
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_ramified_level1 DS hc ![Polynomial.C P, g])

lemma ramified_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {h g : Poly3 K} {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (hc₀_u : IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))))
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀ (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  by_cases hh0 : h.map π₀ = 0
  · -- `h.map π₀ = 0` ⇒ `h'.map π₀ = 0` ⇒ `C(C c) * h' = W * C P` ⇒ empty on `D(C(C c))`!
    have hh'0 : h.derivative.map π₀ = 0 := by
      rw [← Polynomial.derivative_map, hh0, Polynomial.derivative_zero]
    have hmem : h.derivative.map π₀ ∈
        Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₀) := by
      rw [hh'0]; exact Ideal.zero_mem _
    obtain ⟨c, W, _, hc_ne, hEq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP Fin.elim0 h.derivative hmem
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hEq
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c)))
      (ramified_level2_strat_closed D P g c hc_ne) ?_
    let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c)))
    have hc_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c)))
    have hch'_D' : D'.φ (Polynomial.C (Polynomial.C c)) * D'.φ h.derivative =
        D'.φ W * D'.φ (Polynomial.C P) := by
      have h0 := congrArg D'.φ hEq; simpa only [map_mul] using h0
    refine SpecSupportVanishes.of_one_mem ?_
    have hin : D'.φ (Polynomial.C (Polynomial.C c)) * D'.φ h.derivative ∈
        Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) := by
      rw [hch'_D']; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    exact Ideal.eq_top_of_isUnit_mem _ hin (hc_u.mul D'.h_deriv_unit) ▸ Submodule.mem_top
  · -- `h.map π₀ ≠ 0`: split `sqfreePart (h.map π₀) = d₁ * q₁` relative to `g.map π₀`.
    obtain ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ :=
      sqfree_gcd_split hh0 (g.map π₀)
    obtain ⟨d₁F, _, hd₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hd₁_mon
    obtain ⟨q₁F, _, hq₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hq₁_mon
    obtain ⟨cD, D₁, hcD_ne, hD₁_map⟩ := exists_clear_denom_poly3_poly1 d₁F
    obtain ⟨cQ, Q₁, hcQ_ne, hQ₁_map⟩ := exists_clear_denom_poly3_poly1 q₁F
    have hcDF : ι₀ cD ≠ 0 := fun h0 => hcD_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hcQF : ι₀ cQ ≠ 0 := fun h0 => hcQ_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hcD_E₁ : qP (Polynomial.C (ι₀ cD)) ≠ 0 := by
      intro h0
      rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
      have hle := Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcDF)
      rw [Polynomial.natDegree_C] at hle
      exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
    have hcQ_E₁ : qP (Polynomial.C (ι₀ cQ)) ≠ 0 := by
      intro h0
      rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
      have hle := Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcQF)
      rw [Polynomial.natDegree_C] at hle
      exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
    have hD₁_pi0 : D₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁ := by
      have hc : D₁.map π₀ = (D₁.map Φ₀).map qP := by
        change D₁.map (qP.comp Φ₀) = _; rw [Polynomial.map_map]
      rw [hc, hD₁_map, Polynomial.map_mul, Polynomial.map_C, hd₁F_map]
    have hQ₁_pi0 : Q₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁ := by
      have hc : Q₁.map π₀ = (Q₁.map Φ₀).map qP := by
        change Q₁.map (qP.comp Φ₀) = _; rw [Polynomial.map_map]
      rw [hc, hQ₁_map, Polynomial.map_mul, Polynomial.map_C, hq₁F_map]
    -- 1. `IsCoprime d₁ q₁`
    have h1_dq : (1 : Poly3 K).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![D₁, Q₁] i).map π₀) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [Polynomial.map_one]
      have h1 : (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u) * (![D₁, Q₁] 0).map π₀ +
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * (![D₁, Q₁] 1).map π₀ := by
        change (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u) * D₁.map π₀ +
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * Q₁.map π₀
        rw [hD₁_pi0, hQ₁_pi0]
        have t1 : Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁) = u * d₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cD)))⁻¹ * qP (Polynomial.C (ι₀ cD))) *
                (u * d₁) := by rw [map_mul]; ring
            _ = u * d₁ := by rw [inv_mul_cancel₀ hcD_E₁, map_one, one_mul]
        have t2 : Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) = v * q₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
                (v * q₁) := by rw [map_mul]; ring
            _ = v * q₁ := by rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        rw [t1, t2, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨c₁, W₁, U₁, hc₁_ne, hc₁_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![D₁, Q₁] 1 h1_dq
    rw [mul_one, Fin.sum_univ_two] at hc₁_eq
    -- 2. `IsCoprime q₁ (g.map π₀)`
    have h1_qg : (1 : Poly3 K).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![Q₁, g] i).map π₀) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [Polynomial.map_one]
      have h1 : (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * (![Q₁, g] 0).map π₀ +
          v * (![Q₁, g] 1).map π₀ := by
        change (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ + v * g.map π₀
        rw [hQ₁_pi0]
        have t1 : Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) = u * q₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
                (u * q₁) := by rw [map_mul]; ring
            _ = u * q₁ := by rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        rw [t1, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨c₂, W₂, U₂, hc₂_ne, hc₂_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![Q₁, g] 1 h1_qg
    rw [mul_one, Fin.sum_univ_two] at hc₂_eq
    -- 3. `d₁ ∣ g.map π₀`
    have hg_D₁ : g.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => D₁.map π₀) := by
      obtain ⟨w, hw⟩ := hd₁_g
      have h1 : g.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * w) * D₁.map π₀ := by
        rw [hw, hD₁_pi0]
        calc d₁ * w = Polynomial.C ((qP (Polynomial.C (ι₀ cD)))⁻¹ * qP (Polynomial.C (ι₀ cD))) *
              (d₁ * w) := by rw [inv_mul_cancel₀ hcD_E₁, map_one, one_mul]
          _ = _ := by rw [map_mul]; ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨c₃, W₃, U₃, hc₃_ne, hc₃_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => D₁) g hg_D₁
    rw [Fin.sum_univ_one] at hc₃_eq
    -- 4. `h.map π₀ ∣ (d₁ * q₁)^N`
    have hDQ_mem : ((D₁ * Q₁) ^ N).map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => h.map π₀) := by
      rw [Polynomial.map_pow, Polynomial.map_mul, hD₁_pi0, hQ₁_pi0]
      obtain ⟨w, hw⟩ := hh_dvd
      have h1 : (Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁ *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁)) ^ N =
          ((Polynomial.C (qP (Polynomial.C (ι₀ cD))) * Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * w) *
            h.map π₀ := by
        calc _ = (Polynomial.C (qP (Polynomial.C (ι₀ cD))) *
                Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * (d₁ * q₁) ^ N := by ring
          _ = (Polynomial.C (qP (Polynomial.C (ι₀ cD))) *
                Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * (h.map π₀ * w) := by rw [hw]
          _ = _ := by ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨c₄, W₄, U₄, hc₄_ne, hc₄_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hc₄_eq
    -- 5. `IsCoprime p p.derivative` ⇒ `C c₅ = U₅ * P + V₅ * P.derivative`
    have h_P'_clear : ∃ (c₅ : Poly1 K) (U₅ V₅ : Poly2 K), c₅ ≠ 0 ∧
        Polynomial.C c₅ = U₅ * P + V₅ * P.derivative := by
      obtain ⟨u, v, huv⟩ := hp_cop
      obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * u)
      obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * v)
      refine ⟨cu * cv, Polynomial.C cv * U, Polynomial.C cu * V, mul_ne_zero hcu hcv, ?_⟩
      apply hΦ₀_inj
      change (Polynomial.C (cu * cv)).map ι₀ = (Polynomial.C cv * U * P + Polynomial.C cu * V * P.derivative).map ι₀
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
        hU, hV, hPmap, ← Polynomial.derivative_map, hPmap, Polynomial.derivative_C_mul]
      symm
      calc Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₀)⁻¹ * u)) *
              (Polynomial.C (ι₀ c₀) * p) +
            Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₀)⁻¹ * v)) *
              (Polynomial.C (ι₀ c₀) * p.derivative)
          = Polynomial.C (ι₀ (cu * cv)) *
              (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀) * (u * p + v * p.derivative)) := by
            rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (ι₀ (cu * cv)) := by
            rw [inv_mul_cancel₀ hc₀F, map_one, one_mul, huv, mul_one]
    obtain ⟨c₅, U₅, V₅, hc₅_ne, hc₅_eq⟩ := h_P'_clear
    let c_all : Poly1 K := c₁ * c₂ * c₃ * c₄ * c₅
    have hc_all_ne : c_all ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne) hc₄_ne) hc₅_ne
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all)))
      (ramified_level2_strat_closed D P g c_all hc_all_ne) ?_
    let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₁)) *
        D'.φ (Polynomial.C (Polynomial.C c₂)) * D'.φ (Polynomial.C (Polynomial.C c₃)) *
        D'.φ (Polynomial.C (Polynomial.C c₄)) * D'.φ (Polynomial.C (Polynomial.C c₅))) := by
      have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
          D'.φ (Polynomial.C (Polynomial.C c₁)) * D'.φ (Polynomial.C (Polynomial.C c₂)) *
          D'.φ (Polynomial.C (Polynomial.C c₃)) * D'.φ (Polynomial.C (Polynomial.C c₄)) *
          D'.φ (Polynomial.C (Polynomial.C c₅)) := by
        dsimp only [c_all]; simp only [map_mul]
      rwa [hmul] at hc_all_u
    have h1234 := isUnit_of_mul_isUnit_left hprod_u
    have h123 := isUnit_of_mul_isUnit_left h1234
    have h12 := isUnit_of_mul_isUnit_left h123
    have hc₁_u := isUnit_of_mul_isUnit_left h12
    have hc₂_u := isUnit_of_mul_isUnit_right h12
    have hc₃_u := isUnit_of_mul_isUnit_right h123
    have hc₄_u := isUnit_of_mul_isUnit_right h1234
    have hc₅_u := isUnit_of_mul_isUnit_right hprod_u
    have hc₀_u' : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀))) :=
      hc₀_u.map (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))))
    have hc₁_D' : D'.φ (Polynomial.C (Polynomial.C c₁)) =
        D'.φ W₁ * D'.φ (Polynomial.C P) + (D'.φ (U₁ 0) * D'.φ D₁ + D'.φ (U₁ 1) * D'.φ Q₁) := by
      have h0 := congrArg D'.φ hc₁_eq
      simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
    have hcov : (1 : Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))) ∈
        Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
        Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
      have hc₁_in : D'.φ (Polynomial.C (Polynomial.C c₁)) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
          Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
        rw [hc₁_D']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
      exact Ideal.eq_top_of_isUnit_mem _ hc₁_in hc₁_u ▸ Submodule.mem_top
    refine SpecSupportVanishes.of_cover ![D'.φ D₁, D'.φ Q₁] hcov fun j => ?_
    fin_cases j
    · -- On `D(D'.φ D₁)`: empty locus!
      change SpecSupportVanishes K (Localization.Away (D'.φ D₁))
        (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ D₁)
      have hD₁_u : IsUnit (D''.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ D₁)
      have hc₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₂))) := hc₂_u.map (awayMap (D'.φ D₁))
      have hc₄_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₄))) := hc₄_u.map (awayMap (D'.φ D₁))
      have hc₄_D'' : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N =
          D''.φ W₄ * D''.φ (Polynomial.C P) + D''.φ (U₄ 0) * D''.φ h := by
        have h0 := congrArg D''.φ hc₄_eq
        simpa only [map_add, map_mul, map_pow] using h0
      have hc₂_D'' : D''.φ (Polynomial.C (Polynomial.C c₂)) =
          D''.φ W₂ * D''.φ (Polynomial.C P) + (D''.φ (U₂ 0) * D''.φ Q₁ + D''.φ (U₂ 1) * D''.φ g) := by
        have h0 := congrArg D''.φ hc₂_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D'.φ D₁)),
          (∀ k : Fin 1, (![(1 : Localization.Away (D'.φ D₁))] k) ∈ p.asIdeal) ↔
          (∀ k : Fin 3, (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
        · intro h3 _
          have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h3 2)
          have hmul : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hc₄_D'']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₄_u'')
          have hQ₁_in : D''.φ Q₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
          have hc₂_in : D''.φ (Polynomial.C (Polynomial.C c₂)) ∈ p.asIdeal := by
            rw [hc₂_D'']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
                (p.asIdeal.mul_mem_left _ (h3 1)))
          exact Ideal.eq_top_of_isUnit_mem p.asIdeal hc₂_in hc₂_u'' ▸ Submodule.mem_top
      exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
        (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))
    · change SpecSupportVanishes K (Localization.Away (D'.φ Q₁))
        (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ Q₁)
      have hfun0 : (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) =
          ![D''.φ (Polynomial.C P), D''.φ g, D''.ψ CyclicAffine3.uGen] := by
        funext i; fin_cases i <;> rfl
      rw [hfun0]
      exact ramified_level2_irred_openQ1 D'' p P c₀ hp_irr hc₀ hPlc hPmap qP hker_qP hh0
        D₁ Q₁ N c₃ c₄ c₅ W₃ W₄ U₃ U₄ U₅ V₅ hc₃_eq hc₄_eq hc₅_eq
        (IsLocalization.Away.algebraMap_isUnit (D'.φ Q₁))
        (hc₀_u'.map (awayMap (D'.φ Q₁)))
        (hc₃_u.map (awayMap (D'.φ Q₁)))
        (hc₄_u.map (awayMap (D'.φ Q₁)))
        (hc₅_u.map (awayMap (D'.φ Q₁)))

end RamLevel2aProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamLevel2aBundle.{u} where
  ramified_level2_strat_closed := FptCech.ramified_level2_strat_closed
  ramified_level2_irred := FptCech.ramified_level2_irred

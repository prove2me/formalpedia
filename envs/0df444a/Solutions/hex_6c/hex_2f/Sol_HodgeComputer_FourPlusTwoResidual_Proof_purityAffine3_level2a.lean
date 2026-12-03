-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:42:03.258399+00:00
-- url     : https://prove2.me/submissions/ca45d7c3-2db0-4d0f-9422-bf7e77e7e0ef

import Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI
import Theorems.hex_5a.hex_a7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level0
import Theorems.hex_88.hex_7f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Level2aProof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_etale3_level0 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    {b₀ : Poly2 K} (hb₀ : b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level0.{u}).specSupportVanishes_etale3_level0 E ha₀_mon ha₀_irr hb₀ fs

private theorem specSupportVanishes_etale3_level1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level1.{u}).specSupportVanishes_etale3_level1 E ha₀ fs hndvd

omit [CharZero K] in
private lemma isRelPrime_not_dvd_CC {f g : Poly3 K} (hfg : IsRelPrime f g)
    (r : Poly1 K) (hr : Irreducible r) :
    ¬(Polynomial.C (Polynomial.C r) ∣ f ∧ Polynomial.C (Polynomial.C r) ∣ g) := by
  rintro ⟨hf, hg⟩
  have hu : IsUnit (Polynomial.C (Polynomial.C r)) := hfg hf hg
  exact hr.not_isUnit (Polynomial.isUnit_C.mp (Polynomial.isUnit_C.mp hu))

private lemma level2_strat_closed {f g : Poly3 K} (hfg : IsRelPrime f g)
    {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
    (P : Poly2 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
        (ES.φ (Polynomial.C (Polynomial.C c)))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin 4,
        (finCons (ES.φ (Polynomial.C (Polynomial.C c))) (ES.φ ∘ ![Polynomial.C P, f, g])) k ∈ p.asIdeal) ↔
      (∀ k : Fin 4,
        (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
          (ES.φ (Polynomial.C (Polynomial.C c)))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k; fin_cases k
      · exact h 1
      · exact h 2
      · exact h 3
      · exact h 0
    · intro h k; fin_cases k
      · exact h 3
      · exact h 0
      · exact h 1
      · exact h 2
  refine SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level1 ES hc ![Polynomial.C P, f, g] fun r hr _ => ?_)
  by_cases hrf : Polynomial.C (Polynomial.C r) ∣ f
  · exact ⟨2, fun hrg => isRelPrime_not_dvd_CC hfg r hr ⟨hrf, hrg⟩⟩
  · exact ⟨1, hrf⟩

private lemma specSupportVanishes_etale3_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {f g : Poly3 K} (hfg : IsRelPrime f g)
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4 := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  have hP_ne : P ≠ 0 := fun h0 => hc₀ (by rw [← hPlc, h0, Polynomial.leadingCoeff_zero])
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀ (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  have hfg_nz : f.map π₀ ≠ 0 ∨ g.map π₀ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hf0, hg0⟩ := hboth
    let P_prim : Poly2 K := P.primPart
    have hP_prim : P_prim.IsPrimitive := Polynomial.isPrimitive_primPart P
    have hP_prim_deg : P_prim.natDegree = p.natDegree := by
      rw [Polynomial.natDegree_primPart P, ← Polynomial.natDegree_map_eq_of_injective hι₀_inj P,
        hPmap, Polynomial.natDegree_C_mul hc₀F]
    have hP_prim_notu : ¬IsUnit P_prim := by
      intro hu
      have h0 : P_prim.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos : 0 < p.natDegree := natDegree_pos_of_irreducible hp_irr
      omega
    have hP_prim_map_dvd : P_prim.map ι₀ ∣ p := by
      have hPeq := Polynomial.eq_C_content_mul_primPart P
      refine ⟨Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ P.content), ?_⟩
      have h1 : Polynomial.C (ι₀ c₀) * p = Polynomial.C (ι₀ P.content) * P_prim.map ι₀ := by
        rw [← hPmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← hPeq]
      calc p = Polynomial.C (ι₀ c₀)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀F, map_one, one_mul]
        _ = Polynomial.C (ι₀ c₀)⁻¹ * (Polynomial.C (ι₀ P.content) * P_prim.map ι₀) := by rw [h1]
        _ = P_prim.map ι₀ * Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ P.content) := by rw [map_mul]; ring
    have hdvd_of_map0 : ∀ h : Poly3 K, h.map π₀ = 0 → Polynomial.C P_prim ∣ h := fun h hh => by
      have hcoeff : ∀ n : ℕ, P_prim ∣ h.coeff n := fun n => by
        have hn : qP ((h.coeff n).map ι₀) = 0 := by
          have h0 : (h.map π₀).coeff n = 0 := by rw [hh, Polynomial.coeff_zero]
          rwa [Polynomial.coeff_map] at h0
        rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at hn
        exact hP_prim.dvd_of_fraction_map_dvd_fraction_map (hP_prim_map_dvd.trans hn)
      choose qf hqf using hcoeff
      refine ⟨∑ n ∈ h.support, Polynomial.monomial n (qf n), ?_⟩
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_C_mul]
      have hsum_coeff : (∑ i ∈ h.support, Polynomial.monomial i (qf i)).coeff n =
          ∑ i ∈ h.support, (Polynomial.monomial i (qf i)).coeff n :=
        Polynomial.finsetSum_coeff _ _ _
      rw [hsum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' h.support n]
      by_cases hn : n ∈ h.support
      · simp only [hn, ↓reduceIte, hqf n]
      · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]
    have hu : IsUnit (Polynomial.C P_prim) :=
      hfg (hdvd_of_map0 f hf0) (hdvd_of_map0 g hg0)
    exact hP_prim_notu (Polynomial.isUnit_C.mp hu)
  let J : Ideal E₁[X] := Ideal.span (Set.range ![f.map π₀, g.map π₀])
  obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    have hzero : ∀ j : Fin 2, (![f.map π₀, g.map π₀] j) = 0 := fun j => by
      have hm : (![f.map π₀, g.map π₀] j) ∈ Ideal.span ({0} : Set E₁[X]) := by
        rw [← h0]; change _ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨j, rfl⟩
      rwa [Ideal.span_singleton_zero, Ideal.mem_bot] at hm
    rcases hfg_nz with hf | hg
    · exact hf (hzero 0)
    · exact hg (hzero 1)
  obtain ⟨q₁, N₁, hq₁_mon, hq₁_cop, hq₁_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_ne
  obtain ⟨q₁F, hq₁F_mon, hq₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hq₁_mon
  obtain ⟨cQ, Q₁, hcQ_ne, hQ₁_map⟩ := exists_clear_denom_poly3_poly1 q₁F
  have hcQF : ι₀ cQ ≠ 0 := fun h0 => hcQ_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  have hQ₁_deg : Q₁.natDegree = q₁F.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hΦ₀_inj Q₁, hQ₁_map,
      Polynomial.natDegree_C_mul_of_mul_ne_zero]
    · rw [hq₁F_mon.leadingCoeff, mul_one]
      exact Polynomial.C_ne_zero.mpr hcQF
  have hQ₁_lc : Q₁.leadingCoeff = Polynomial.C cQ := by
    apply hΦ₀_inj
    change (Q₁.leadingCoeff).map ι₀ = (Polynomial.C cQ).map ι₀
    rw [Polynomial.map_C]
    have h1 : (Q₁.map Φ₀).coeff Q₁.natDegree = (Q₁.leadingCoeff).map ι₀ := Polynomial.coeff_map _ _
    rw [← h1, hQ₁_map, hQ₁_deg, Polynomial.coeff_C_mul]
    change Polynomial.C (ι₀ cQ) * q₁F.leadingCoeff = Polynomial.C (ι₀ cQ)
    rw [hq₁F_mon.leadingCoeff, mul_one]
  have hQ₁_pi0 : Q₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁ := by
    have hcomp : Q₁.map π₀ = (Q₁.map Φ₀).map qP := by
      change Q₁.map (qP.comp Φ₀) = (Q₁.map Φ₀).map qP
      rw [Polynomial.map_map]
    rw [hcomp, hQ₁_map, Polynomial.map_mul, Polynomial.map_C, hq₁F_map]
  have hcQ_E₁ : qP (Polynomial.C (ι₀ cQ)) ≠ 0 := by
    intro h0
    rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
    have hle : p.natDegree ≤ (Polynomial.C (ι₀ cQ)).natDegree :=
      Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcQF)
    rw [Polynomial.natDegree_C] at hle
    exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
  have hQ₁'_pi0 : Q₁.derivative.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁.derivative := by
    rw [← Polynomial.derivative_map, hQ₁_pi0, Polynomial.derivative_C_mul]
  have h_f_mem : f.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => Q₁.map π₀) := by
    have hfJ : f.map π₀ ∈ Ideal.span {g0} := by
      change f.map π₀ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨0, rfl⟩
    rw [Ideal.mem_span_singleton] at hfJ
    obtain ⟨u, hu⟩ := hq₁_dvd.trans hfJ
    have h1 : f.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ := by
      rw [hQ₁_pi0, hu]
      calc q₁ * u = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) * (q₁ * u) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) := by rw [map_mul]; ring
    rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  obtain ⟨c₁, W₁, U₁, hc₁_ne, hc₁_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => Q₁) f h_f_mem
  rw [Fin.sum_univ_one] at hc₁_eq
  have h_g_mem : g.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => Q₁.map π₀) := by
    have hgJ : g.map π₀ ∈ Ideal.span {g0} := by
      change g.map π₀ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨1, rfl⟩
    rw [Ideal.mem_span_singleton] at hgJ
    obtain ⟨u, hu⟩ := hq₁_dvd.trans hgJ
    have h1 : g.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ := by
      rw [hQ₁_pi0, hu]
      calc q₁ * u = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) * (q₁ * u) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) := by rw [map_mul]; ring
    rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  obtain ⟨c₂, W₂, U₂, hc₂_ne, hc₂_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => Q₁) g h_g_mem
  rw [Fin.sum_univ_one] at hc₂_eq
  have h_QN_mem : (Q₁ ^ N₁).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![f, g] i).map π₀) := by
    rw [Polynomial.map_pow, hQ₁_pi0, mul_pow]
    have hqN_J : q₁ ^ N₁ ∈ J := by
      rw [hg0]; change q₁ ^ N₁ ∈ Ideal.span {g0}; rwa [Ideal.mem_span_singleton]
    have hJ_eq : J = Ideal.span (Set.range fun i : Fin 2 => (![f, g] i).map π₀) := by
      dsimp only [J]; congr 1; ext x; constructor <;> (rintro ⟨i, rfl⟩; exact ⟨i, by fin_cases i <;> rfl⟩)
    rw [← hJ_eq]
    exact Ideal.mul_mem_left _ _ hqN_J
  obtain ⟨c₃, W₃, U₃, hc₃_ne, hc₃_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![f, g] (Q₁ ^ N₁) h_QN_mem
  rw [Fin.sum_univ_two] at hc₃_eq
  have h_Q'_mem : (1 : Poly3 K).map π₀ ∈
      Ideal.span (Set.range fun i : Fin 2 => (![Q₁, Q₁.derivative] i).map π₀) := by
    obtain ⟨u, v, huv⟩ := hq₁_cop
    rw [Polynomial.map_one]
    have h1 : (1 : E₁[X]) =
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * (![Q₁, Q₁.derivative] 0).map π₀ +
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * (![Q₁, Q₁.derivative] 1).map π₀ := by
      change (1 : E₁[X]) =
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ +
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * Q₁.derivative.map π₀
      rw [hQ₁_pi0, hQ₁'_pi0]
      calc (1 : E₁[X]) = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
            (u * q₁ + v * q₁.derivative) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul, huv]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u * (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) +
            Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v * (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁.derivative) := by
            rw [map_mul]; ring
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  obtain ⟨c₄, W₄, U₄, hc₄_ne, hc₄_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![Q₁, Q₁.derivative] 1 h_Q'_mem
  rw [mul_one, Fin.sum_univ_two] at hc₄_eq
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
  let c_all : Poly1 K := cQ * c₁ * c₂ * c₃ * c₄ * c₅
  have hc_all_ne : c_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcQ_ne hc₁_ne) hc₂_ne)
      hc₃_ne) hc₄_ne) hc₅_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all)))
    (level2_strat_closed hfg E P c_all hc_all_ne) ?_
  let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
  have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
    IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
  have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C cQ)) *
      E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ (Polynomial.C (Polynomial.C c₂)) *
      E'.φ (Polynomial.C (Polynomial.C c₃)) * E'.φ (Polynomial.C (Polynomial.C c₄)) *
      E'.φ (Polynomial.C (Polynomial.C c₅))) := by
    simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
  have h01234 := isUnit_of_mul_isUnit_left hprod_u
  have h0123 := isUnit_of_mul_isUnit_left h01234
  have h012 := isUnit_of_mul_isUnit_left h0123
  have h01 := isUnit_of_mul_isUnit_left h012
  have hcQ_u := isUnit_of_mul_isUnit_left h01
  have hc₁_u := isUnit_of_mul_isUnit_right h01
  have hc₂_u := isUnit_of_mul_isUnit_right h012
  have hc₃_u := isUnit_of_mul_isUnit_right h0123
  have hc₄_u := isUnit_of_mul_isUnit_right h01234
  have hc₅_u := isUnit_of_mul_isUnit_right hprod_u
  have hc₁_E' : E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ f =
      E'.φ W₁ * E'.φ (Polynomial.C P) + E'.φ (U₁ 0) * E'.φ Q₁ := by
    have h0 := congrArg E'.φ hc₁_eq
    simpa only [map_add, map_mul] using h0
  have hc₂_E' : E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ g =
      E'.φ W₂ * E'.φ (Polynomial.C P) + E'.φ (U₂ 0) * E'.φ Q₁ := by
    have h0 := congrArg E'.φ hc₂_eq
    simpa only [map_add, map_mul] using h0
  have hc₃_E' : E'.φ (Polynomial.C (Polynomial.C c₃)) * (E'.φ Q₁) ^ N₁ =
      E'.φ W₃ * E'.φ (Polynomial.C P) + (E'.φ (U₃ 0) * E'.φ f + E'.φ (U₃ 1) * E'.φ g) := by
    have h0 := congrArg E'.φ hc₃_eq
    simpa only [map_add, map_mul, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hc₄_E' : E'.φ (Polynomial.C (Polynomial.C c₄)) =
      E'.φ W₄ * E'.φ (Polynomial.C P) + (E'.φ (U₄ 0) * E'.φ Q₁ + E'.φ (U₄ 1) * E'.φ Q₁.derivative) := by
    have h0 := congrArg E'.φ hc₄_eq
    simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hc₅_E' : E'.φ (Polynomial.C (Polynomial.C c₅)) =
      E'.φ (Polynomial.C U₅) * E'.φ (Polynomial.C P) +
        E'.φ (Polynomial.C V₅) * E'.φ (Polynomial.C P.derivative) := by
    have h0 : E'.φ (Polynomial.C (Polynomial.C c₅)) =
        E'.φ (Polynomial.C (U₅ * P + V₅ * P.derivative)) := by rw [hc₅_eq]
    simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
  have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))),
      (∀ j : Fin 2, ![E'.φ (Polynomial.C P), E'.φ Q₁] j ∈ p.asIdeal) ↔
      (∀ j : Fin 3, (algebraMap R _ ∘ ![E.φ (Polynomial.C P), E.φ f, E.φ g]) j ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h2 j
      fin_cases j
      · exact h2 0
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ f ∈ p.asIdeal := by
          rw [hc₁_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
        exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁_u)
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ g ∈ p.asIdeal := by
          rw [hc₂_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
        exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
    · intro h3 j
      fin_cases j
      · exact h3 0
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₃)) * (E'.φ Q₁) ^ N₁ ∈ p.asIdeal := by
          rw [hc₃_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 1)) (p.asIdeal.mul_mem_left _ (h3 2)))
        have hpow : (E'.φ Q₁) ^ N₁ ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₃_u)
        exact p.isPrime.mem_of_pow_mem N₁ hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  let d_jac : Poly3 K := Polynomial.C P.derivative * Q₁.derivative
  have hcov : (1 : Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))) ∈
      Ideal.span (Set.range ![E'.φ (Polynomial.C P), E'.φ Q₁]) ⊔
      Ideal.span (Set.range ![E'.φ d_jac]) := by
    let Ibase := Ideal.span (Set.range ![E'.φ (Polynomial.C P), E'.φ Q₁])
    have hP'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ (Polynomial.C P.derivative)} := by
      have hc₅_in : E'.φ (Polynomial.C (Polynomial.C c₅)) ∈
          Ibase ⊔ Ideal.span {E'.φ (Polynomial.C P.derivative)} := by
        rw [hc₅_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      exact Ideal.eq_top_of_isUnit_mem _ hc₅_in hc₅_u ▸ Submodule.mem_top
    have hQ'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ Q₁.derivative} := by
      have hc₄_in : E'.φ (Polynomial.C (Polynomial.C c₄)) ∈
          Ibase ⊔ Ideal.span {E'.φ Q₁.derivative} := by
        rw [hc₄_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
      exact Ideal.eq_top_of_isUnit_mem _ hc₄_in hc₄_u ▸ Submodule.mem_top
    have hprod1 := one_mem_sup_span_mul Ibase hP'mem hQ'mem
    have hrange : Set.range ![E'.φ d_jac] =
        ({E'.φ (Polynomial.C P.derivative) * E'.φ Q₁.derivative} : Set _) := by
      ext x; simp [d_jac, map_mul]
    rwa [hrange]
  refine SpecSupportVanishes.of_cover ![E'.φ d_jac] hcov fun j => ?_
  fin_cases j
  change SpecSupportVanishes K (Localization.Away (E'.φ d_jac))
    (algebraMap (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all))))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C P), E'.φ Q₁]) 4
  let E'' := E'.localization_away (E'.φ d_jac)
  have hd_u : IsUnit (E''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E'.φ d_jac)
  have hmul_u : IsUnit (E''.φ (Polynomial.C P.derivative) * E''.φ Q₁.derivative) := by
    simpa [d_jac, map_mul] using hd_u
  have hcQ_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C cQ))) := hcQ_u.map (awayMap (E'.φ d_jac))
  have hfun : (algebraMap (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all))))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C P), E'.φ Q₁]) =
      ![E''.φ (Polynomial.C P), E''.φ Q₁] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact E''.vanish_y1_y2 hP_ne (Polynomial.C_ne_zero.mpr hcQ_ne) hQ₁_lc hcQ_u''
    (isUnit_of_mul_isUnit_left hmul_u) (isUnit_of_mul_isUnit_right hmul_u)

end Level2aProof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Level2aBundle.{u} where
  isRelPrime_not_dvd_CC := FptCech.isRelPrime_not_dvd_CC
  level2_strat_closed := FptCech.level2_strat_closed
  specSupportVanishes_etale3_level2_irred := FptCech.specSupportVanishes_etale3_level2_irred

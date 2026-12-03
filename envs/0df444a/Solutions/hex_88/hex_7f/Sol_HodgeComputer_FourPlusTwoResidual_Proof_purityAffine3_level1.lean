-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:40:54.611317+00:00
-- url     : https://prove2.me/submissions/09e2c4ac-c129-4900-b87e-67e2c8738b49

import Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI
import Theorems.hex_5a.hex_a7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level0

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Level1Proof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_etale3_level0 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    {b₀ : Poly2 K} (hb₀ : b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level0.{u}).specSupportVanishes_etale3_level0 E ha₀_mon ha₀_irr hb₀ fs

private lemma level1_strat_closed {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
    {m : ℕ} (fs : Fin m → Poly3 K) (B : Poly2 K)
    (hB : B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc (finCons (ES.φ (Polynomial.C (Polynomial.C a))) (ES.φ ∘ fs))
        (ES.φ (Polynomial.C B))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin (m + 2),
        (finCons (ES.φ (Polynomial.C (Polynomial.C a)))
          (finCons (ES.φ (Polynomial.C B)) (ES.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2),
        (finSnoc (finCons (ES.φ (Polynomial.C (Polynomial.C a))) (ES.φ ∘ fs))
          (ES.φ (Polynomial.C B))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [finSnoc, Fin.snoc_last]; exact h 1
      · rw [finSnoc, Fin.snoc_castSucc]
        refine Fin.cases (h 0) (fun i => h i.succ.succ) k'
    · intro h k
      refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun i => ?_) k') k
      · have h0 := h (0 : Fin (m + 1)).castSucc
        rwa [finSnoc, Fin.snoc_castSucc] at h0
      · have hl := h (Fin.last (m + 1))
        rwa [finSnoc, Fin.snoc_last] at hl
      · have hi := h i.succ.castSucc
        rwa [finSnoc, Fin.snoc_castSucc] at hi
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level0 ES ha_mon ha_irr hB fs)

private lemma specSupportVanishes_etale3_level1_irred {K₁ : Type u} [Field K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    (q : (FractionRing K₁[X])[X]) (hq_mon : q.Monic) (hq_cop : IsCoprime q q.derivative)
    {m : ℕ} (fs : Fin m → Poly3 K) (N : ℕ)
    (hq_dvd : ∀ i : Fin m, q ∣ ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))
    (hq_pow : q ^ N ∈ Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hcop_a : IsCoprime a a.derivative := irreducible_isCoprime_derivative ha_irr
  obtain ⟨b₀, p, hb₀_ne, hp_lc, hp_deg, hp_map⟩ := exists_clear_denom_poly_monic hq_mon
  have hp_ne : p ≠ 0 := fun h0 => hb₀_ne (by rw [← hp_lc, h0, Polynomial.leadingCoeff_zero])
  obtain ⟨P, hP_map, hP_deg, hP_lc⟩ := exists_lift_same_natDegree_of_surjective Φ₁ hΦ₁_surj hp_ne
  let B₀ : Poly2 K := P.leadingCoeff
  have hB₀_map : B₀.map π₁ = b₀ := by
    change Φ₁ P.leadingCoeff = b₀
    rw [hP_lc, hp_lc]
  have hB₀_ne_mod : B₀.map π₁ ≠ 0 := hB₀_map.symm ▸ hb₀_ne
  have hB₀_ne : B₀ ≠ 0 := fun h0 => hB₀_ne_mod (by rw [h0, Polynomial.map_zero])
  have hΨ₁F_P : Ψ₁F P = Polynomial.C (ι₁ b₀) * q := by
    change (P.map Φ₁).map ι₁ = Polynomial.C (ι₁ b₀) * q
    rw [hP_map, hp_map]
  have hb₀F : ι₁ b₀ ≠ 0 := fun h0 =>
    hb₀_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
  have hΨ₁F_P' : Ψ₁F P.derivative = Polynomial.C (ι₁ b₀) * q.derivative := by
    change (P.derivative.map Φ₁).map ι₁ = Polynomial.C (ι₁ b₀) * q.derivative
    rw [← Polynomial.derivative_map, hP_map, ← Polynomial.derivative_map, hp_map,
      Polynomial.derivative_C_mul]
  have hfs_clear : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
      Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * P := fun i => by
    obtain ⟨u, hu⟩ := hq_dvd i
    have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F P) := by
      have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F P := by
        rw [hΨ₁F_P, hu]
        calc q * u = Polynomial.C ((ι₁ b₀)⁻¹ * ι₁ b₀) * (q * u) := by
              rw [inv_mul_cancel₀ hb₀F, map_one, one_mul]
          _ = Polynomial.C (ι₁ b₀)⁻¹ * u * (Polynomial.C (ι₁ b₀) * q) := by
              rw [map_mul]; ring
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker (fun _ : Fin 1 => P) (fs i) hmem
    refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩
    simpa [Fin.sum_univ_one] using hBi_eq
  choose B₁f W₁f V₁f hB₁f_ne hB₁f_eq using hfs_clear
  let B₁ : Poly2 K := ∏ i : Fin m, B₁f i
  have hB₁_ne : B₁.map π₁ ≠ 0 := by
    rw [Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₁f_ne i
  have hPN_mem_F : Ψ₁F (P ^ N) ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
    rw [map_pow, hΨ₁F_P, mul_pow]
    exact Ideal.mul_mem_left _ _ hq_pow
  obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
    exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs (P ^ N) hPN_mem_F
  have h1_cop_F : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![P, P.derivative] i)) := by
    obtain ⟨u, v, huv⟩ := hq_cop
    rw [map_one]
    have h1 : (1 : F₁[X]) =
        (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F (![P, P.derivative] 0) +
        (Polynomial.C (ι₁ b₀)⁻¹ * v) * Ψ₁F (![P, P.derivative] 1) := by
      change (1 : F₁[X]) =
        (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F P +
        (Polynomial.C (ι₁ b₀)⁻¹ * v) * Ψ₁F P.derivative
      rw [hΨ₁F_P, hΨ₁F_P']
      calc (1 : F₁[X]) = Polynomial.C ((ι₁ b₀)⁻¹ * ι₁ b₀) * (u * q + v * q.derivative) := by
            rw [inv_mul_cancel₀ hb₀F, map_one, one_mul, huv]
        _ = Polynomial.C (ι₁ b₀)⁻¹ * u * (Polynomial.C (ι₁ b₀) * q) +
            Polynomial.C (ι₁ b₀)⁻¹ * v * (Polynomial.C (ι₁ b₀) * q.derivative) := by
            rw [map_mul]; ring
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  obtain ⟨B₃, W₃, U₃, hB₃_ne, hB₃_eq⟩ :=
    exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker ![P, P.derivative] 1 h1_cop_F
  rw [mul_one, Fin.sum_univ_two] at hB₃_eq
  let B : Poly2 K := B₀ * B₁ * B₂ * B₃
  have hB_ne : B.map π₁ ≠ 0 := by
    simp only [B, Polynomial.map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB₀_ne_mod hB₁_ne) hB₂_ne) hB₃_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
    (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
  let E' := E.localization_away (E.φ (Polynomial.C B))
  have hB_unit : IsUnit (E'.φ (Polynomial.C B)) :=
    IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
  have hB_prod : IsUnit (E'.φ (Polynomial.C B₀) * E'.φ (Polynomial.C B₁) *
      E'.φ (Polynomial.C B₂) * E'.φ (Polynomial.C B₃)) := by
    simpa [B, Polynomial.C_mul, map_mul] using hB_unit
  have hB₀₁₂_u := isUnit_of_mul_isUnit_left hB_prod
  have hB₀₁_u := isUnit_of_mul_isUnit_left hB₀₁₂_u
  have hB₀_u := isUnit_of_mul_isUnit_left hB₀₁_u
  have hB₁_u := isUnit_of_mul_isUnit_right hB₀₁_u
  have hB₂_u := isUnit_of_mul_isUnit_right hB₀₁₂_u
  have hB₃_u := isUnit_of_mul_isUnit_right hB_prod
  have hB₁f_u : ∀ i : Fin m, IsUnit (E'.φ (Polynomial.C (B₁f i))) := fun i => by
    have hfac : E'.φ (Polynomial.C B₁) =
        E'.φ (Polynomial.C (B₁f i)) *
          E'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₁f j)) := by
      rw [← map_mul, ← Polynomial.C_mul,
        Finset.mul_prod_erase Finset.univ B₁f (Finset.mem_univ i)]
    rw [hfac] at hB₁_u
    exact isUnit_of_mul_isUnit_left hB₁_u
  have hB₁f_E' : ∀ i : Fin m, E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) =
      E'.φ (W₁f i) * E'.φ (Polynomial.C (Polynomial.C a)) + E'.φ (V₁f i) * E'.φ P := fun i => by
    have h0 := congrArg E'.φ (hB₁f_eq i)
    simpa only [map_add, map_mul] using h0
  have hB₂_E' : E'.φ (Polynomial.C B₂) * (E'.φ P) ^ N =
      E'.φ W₂ * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U₂ i) * E'.φ (fs i) := by
    have h0 := congrArg E'.φ hB₂_eq
    simpa only [map_add, map_mul, map_pow, map_sum] using h0
  have hB₃_E' : E'.φ (Polynomial.C B₃) =
      E'.φ W₃ * E'.φ (Polynomial.C (Polynomial.C a)) +
        (E'.φ (U₃ 0) * E'.φ P + E'.φ (U₃ 1) * E'.φ P.derivative) := by
    have h0 := congrArg E'.φ hB₃_eq
    simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C B))),
      (∀ j : Fin 2, ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P] j ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 1),
        (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h2 k
      refine Fin.cases (h2 0) (fun i => ?_) k
      have hmul_in : E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) ∈ p.asIdeal := by
        rw [hB₁f_E' i]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
      exact (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₁f_u i))
    · intro hm j
      fin_cases j
      · exact hm 0
      · have hmul_in : E'.φ (Polynomial.C B₂) * (E'.φ P) ^ N ∈ p.asIdeal := by
          rw [hB₂_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hm 0))
            (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hm i.succ))
        have hpow_in : (E'.φ P) ^ N ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₂_u)
        exact p.isPrime.mem_of_pow_mem N hpow_in
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  let d_jac : Poly3 K := Polynomial.C (Polynomial.C a.derivative) * P.derivative
  have hcov : (1 : Localization.Away (E.φ (Polynomial.C B))) ∈
      Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) ⊔
      Ideal.span (Set.range ![E'.φ d_jac]) := by
    let Ibase := Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P])
    have ha'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ (Polynomial.C (Polynomial.C a.derivative))} := by
      obtain ⟨u, v, huv⟩ := hcop_a
      have h1 : E'.φ (Polynomial.C (Polynomial.C u)) * E'.φ (Polynomial.C (Polynomial.C a)) +
          E'.φ (Polynomial.C (Polynomial.C v)) * E'.φ (Polynomial.C (Polynomial.C a.derivative)) = 1 := by
        have h0 : E'.φ (Polynomial.C (Polynomial.C (u * a + v * a.derivative))) = 1 := by
          rw [huv, map_one, map_one, map_one]
        simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
      rw [← h1]
      exact Submodule.add_mem_sup
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    have hP'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ P.derivative} := by
      have hB₃_in : E'.φ (Polynomial.C B₃) ∈ Ibase ⊔ Ideal.span {E'.φ P.derivative} := by
        rw [hB₃_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
      exact Ideal.eq_top_of_isUnit_mem _ hB₃_in hB₃_u ▸ Submodule.mem_top
    have hprod1 := one_mem_sup_span_mul Ibase ha'mem hP'mem
    have hrange : Set.range ![E'.φ d_jac] =
        ({E'.φ (Polynomial.C (Polynomial.C a.derivative)) * E'.φ P.derivative} : Set _) := by
      ext x; simp [d_jac, map_mul]
    rwa [hrange]
  refine SpecSupportVanishes.of_cover ![E'.φ d_jac] hcov fun j => ?_
  fin_cases j
  change SpecSupportVanishes K (Localization.Away (E'.φ d_jac))
    (algebraMap (Localization.Away (E.φ (Polynomial.C B))) (Localization.Away (E'.φ d_jac)) ∘
      ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) 4
  let E'' := E'.localization_away (E'.φ d_jac)
  have hd_u : IsUnit (E''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E'.φ d_jac)
  have hmul_u : IsUnit (E''.φ (Polynomial.C (Polynomial.C a.derivative)) * E''.φ P.derivative) := by
    simpa [d_jac, map_mul] using hd_u
  have hB₀_u'' : IsUnit (E''.φ (Polynomial.C B₀)) := hB₀_u.map (awayMap (E'.φ d_jac))
  have hfun : (algebraMap (Localization.Away (E.φ (Polynomial.C B)))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) =
      ![E''.φ (Polynomial.C (Polynomial.C a)), E''.φ P] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact E''.vanish_y0_y2 ha_mon.ne_zero hB₀_ne rfl hB₀_u''
    (isUnit_of_mul_isUnit_left hmul_u) (isUnit_of_mul_isUnit_right hmul_u)

private lemma specSupportVanishes_etale3_level1_inner {K₁ : Type u} [Field K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    (d : ℕ) :
    ∀ {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (q : (FractionRing K₁[X])[X]),
      q.Monic → IsCoprime q q.derivative → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      (∀ i : Fin m, q ∣ ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i)) →
      (∃ N : ℕ, q ^ N ∈ Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))) →
      SpecSupportVanishes K R
        (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ E q hq_mon hq_cop hdeg m fs hq_dvd ⟨N, hq_pow⟩
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Inner Case 1: `q.natDegree = 0` (`q = 1`), so `1 ∈ Ideal.span (Ψ₁F ∘ fs)`.
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1mem : Ψ₁F 1 ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
        rw [map_one]
        rw [hq1, one_pow] at hq_pow
        exact hq_pow
      obtain ⟨B, W, U, hB_ne, hB_eq⟩ := exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs 1 h1mem
      rw [mul_one] at hB_eq
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
        (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
      let E' := E.localization_away (E.φ (Polynomial.C B))
      have hBu : IsUnit (E'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
      refine SpecSupportVanishes.of_one_mem ?_
      have hCB_eq : E'.φ (Polynomial.C B) =
          E'.φ W * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U i) * E'.φ (fs i) := by
        have h0 := congrArg E'.φ hB_eq
        simpa only [map_add, map_mul, map_sum] using h0
      have hCB_in : E'.φ (Polynomial.C B) ∈
          Ideal.span (Set.range (algebraMap R (Localization.Away (E.φ (Polynomial.C B))) ∘
            finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs))) := by
        rw [hCB_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.succ, rfl⟩))
      exact Ideal.eq_top_of_isUnit_mem _ hCB_in hBu ▸ Submodule.mem_top
    · -- Inner Case 2: `Irreducible q` → delegated to `level1_irred`.
      exact specSupportVanishes_etale3_level1_irred ha_mon ha_irr π₁ hπ₁_surj hker E q hq_mon
        hq_cop fs N hq_dvd hq_pow
    · -- Inner Case 3: `q = q₁ * q₂` coprime strictly smaller → split and apply IH to `![P₂]` and `![P₁]`.
      obtain ⟨b₁, p₁, hb₁_ne, _, _, hp₁_map⟩ := exists_clear_denom_poly_monic hq₁_mon
      obtain ⟨b₂, p₂, hb₂_ne, _, _, hp₂_map⟩ := exists_clear_denom_poly_monic hq₂_mon
      obtain ⟨P₁, hP₁_map⟩ := hΨ₁_surj p₁
      obtain ⟨P₂, hP₂_map⟩ := hΨ₁_surj p₂
      have hΨ₁F_P₁ : Ψ₁F P₁ = Polynomial.C (ι₁ b₁) * q₁ := by
        change (Ψ₁ P₁).map ι₁ = _; rw [hP₁_map, hp₁_map]
      have hΨ₁F_P₂ : Ψ₁F P₂ = Polynomial.C (ι₁ b₂) * q₂ := by
        change (Ψ₁ P₂).map ι₁ = _; rw [hP₂_map, hp₂_map]
      have hb₁F : ι₁ b₁ ≠ 0 := fun h0 =>
        hb₁_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
      have hb₂F : ι₁ b₂ ≠ 0 := fun h0 =>
        hb₂_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
      have hΨ₁F_prod : Ψ₁F (P₁ * P₂) = Polynomial.C (ι₁ (b₁ * b₂)) * q := by
        rw [map_mul, hΨ₁F_P₁, hΨ₁F_P₂, hprod, map_mul, Polynomial.C_mul]; ring
      have hfs_clear : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
          Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * (P₁ * P₂) := fun i => by
        obtain ⟨u, hu⟩ := hq_dvd i
        have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F (P₁ * P₂)) := by
          have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ (b₁ * b₂))⁻¹ * u) * Ψ₁F (P₁ * P₂) := by
            rw [hΨ₁F_prod, hu]
            have hne : ι₁ (b₁ * b₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb₁F hb₂F
            calc q * u = Polynomial.C ((ι₁ (b₁ * b₂))⁻¹ * ι₁ (b₁ * b₂)) * (q * u) := by
                  rw [inv_mul_cancel₀ hne, map_one, one_mul]
              _ = Polynomial.C (ι₁ (b₁ * b₂))⁻¹ * u * (Polynomial.C (ι₁ (b₁ * b₂)) * q) := by
                  rw [map_mul]; ring
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
        obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
          exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker (fun _ : Fin 1 => P₁ * P₂) (fs i) hmem
        refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩
        simpa [Fin.sum_univ_one] using hBi_eq
      choose B₁f W₁f V₁f hB₁f_ne hB₁f_eq using hfs_clear
      let B₁ : Poly2 K := ∏ i : Fin m, B₁f i
      have hB₁_ne : B₁.map π₁ ≠ 0 := by
        rw [Polynomial.map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₁f_ne i
      have hPN_mem_F : Ψ₁F ((P₁ * P₂) ^ N) ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
        rw [map_pow, hΨ₁F_prod, mul_pow]
        exact Ideal.mul_mem_left _ _ hq_pow
      obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs ((P₁ * P₂) ^ N) hPN_mem_F
      have h1_cop_F : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![P₁, P₂] i)) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        rw [map_one]
        have h1 : (1 : F₁[X]) =
            (Polynomial.C (ι₁ b₁)⁻¹ * u) * Ψ₁F (![P₁, P₂] 0) +
            (Polynomial.C (ι₁ b₂)⁻¹ * v) * Ψ₁F (![P₁, P₂] 1) := by
          change (1 : F₁[X]) =
            (Polynomial.C (ι₁ b₁)⁻¹ * u) * Ψ₁F P₁ + (Polynomial.C (ι₁ b₂)⁻¹ * v) * Ψ₁F P₂
          rw [hΨ₁F_P₁, hΨ₁F_P₂]
          have h1' : Polynomial.C (ι₁ b₁)⁻¹ * u * (Polynomial.C (ι₁ b₁) * q₁) = u * q₁ := by
            calc _ = Polynomial.C ((ι₁ b₁)⁻¹ * ι₁ b₁) * (u * q₁) := by rw [map_mul]; ring
              _ = u * q₁ := by rw [inv_mul_cancel₀ hb₁F, map_one, one_mul]
          have h2' : Polynomial.C (ι₁ b₂)⁻¹ * v * (Polynomial.C (ι₁ b₂) * q₂) = v * q₂ := by
            calc _ = Polynomial.C ((ι₁ b₂)⁻¹ * ι₁ b₂) * (v * q₂) := by rw [map_mul]; ring
              _ = v * q₂ := by rw [inv_mul_cancel₀ hb₂F, map_one, one_mul]
          rw [h1', h2', huv]
        rw [h1]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
      obtain ⟨B₃, W₃, U₃, hB₃_ne, hB₃_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker ![P₁, P₂] 1 h1_cop_F
      rw [mul_one, Fin.sum_univ_two] at hB₃_eq
      let B : Poly2 K := B₁ * B₂ * B₃
      have hB_ne : B.map π₁ ≠ 0 := by
        simp only [B, Polynomial.map_mul]
        exact mul_ne_zero (mul_ne_zero hB₁_ne hB₂_ne) hB₃_ne
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
        (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
      let E' := E.localization_away (E.φ (Polynomial.C B))
      have hB_unit : IsUnit (E'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
      have hB_prod : IsUnit (E'.φ (Polynomial.C B₁) * E'.φ (Polynomial.C B₂) *
          E'.φ (Polynomial.C B₃)) := by
        simpa [B, Polynomial.C_mul, map_mul] using hB_unit
      have hB₁₂_u := isUnit_of_mul_isUnit_left hB_prod
      have hB₁_u := isUnit_of_mul_isUnit_left hB₁₂_u
      have hB₂_u := isUnit_of_mul_isUnit_right hB₁₂_u
      have hB₃_u := isUnit_of_mul_isUnit_right hB_prod
      have hB₁f_u : ∀ i : Fin m, IsUnit (E'.φ (Polynomial.C (B₁f i))) := fun i => by
        have hfac : E'.φ (Polynomial.C B₁) =
            E'.φ (Polynomial.C (B₁f i)) *
              E'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₁f j)) := by
          rw [← map_mul, ← Polynomial.C_mul,
            Finset.mul_prod_erase Finset.univ B₁f (Finset.mem_univ i)]
        rw [hfac] at hB₁_u
        exact isUnit_of_mul_isUnit_left hB₁_u
      have hB₁f_E' : ∀ i : Fin m, E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) =
          E'.φ (W₁f i) * E'.φ (Polynomial.C (Polynomial.C a)) + E'.φ (V₁f i) * E'.φ (P₁ * P₂) :=
        fun i => by
          have h0 := congrArg E'.φ (hB₁f_eq i)
          simpa only [map_add, map_mul] using h0
      have hB₂_E' : E'.φ (Polynomial.C B₂) * (E'.φ (P₁ * P₂)) ^ N =
          E'.φ W₂ * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U₂ i) * E'.φ (fs i) := by
        have h0 := congrArg E'.φ hB₂_eq
        simpa only [map_add, map_mul, map_pow, map_sum] using h0
      have hB₃_E' : E'.φ (Polynomial.C B₃) =
          E'.φ W₃ * E'.φ (Polynomial.C (Polynomial.C a)) +
            (E'.φ (U₃ 0) * E'.φ P₁ + E'.φ (U₃ 1) * E'.φ P₂) := by
        have h0 := congrArg E'.φ hB₃_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hzl_prod : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C B))),
          (∀ j : Fin 2, ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)] j ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 1),
            (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
        fun p => by
        constructor
        · intro h2 k
          refine Fin.cases (h2 0) (fun i => ?_) k
          have hmul_in : E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) ∈ p.asIdeal := by
            rw [hB₁f_E' i]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
          exact (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₁f_u i))
        · intro hm j
          fin_cases j
          · exact hm 0
          · have hmul_in : E'.φ (Polynomial.C B₂) * (E'.φ (P₁ * P₂)) ^ N ∈ p.asIdeal := by
              rw [hB₂_E']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hm 0))
                (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hm i.succ))
            have hpow_in : (E'.φ (P₁ * P₂)) ^ N ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₂_u)
            exact p.isPrime.mem_of_pow_mem N hpow_in
      refine SpecSupportVanishes.of_zeroLocus_eq hzl_prod ?_
      have hcov : (1 : Localization.Away (E.φ (Polynomial.C B))) ∈
          Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) ⊔
          Ideal.span (Set.range ![E'.φ P₁, E'.φ P₂]) := by
        have hB₃_in : E'.φ (Polynomial.C B₃) ∈
            Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) ⊔
              Ideal.span (Set.range ![E'.φ P₁, E'.φ P₂]) := by
          rw [hB₃_E']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.add_mem _
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        exact Ideal.eq_top_of_isUnit_mem _ hB₃_in hB₃_u ▸ Submodule.mem_top
      refine SpecSupportVanishes.of_cover ![E'.φ P₁, E'.φ P₂] hcov fun j => ?_
      fin_cases j
      · -- On `D(E'.φ P₁)`: `V(a, P₁ * P₂) = V(a, P₂)` → IH for `q₂`.
        change SpecSupportVanishes K (Localization.Away (E'.φ P₁))
          (awayMap (E'.φ P₁) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) 4
        let E'' := E'.localization_away (E'.φ P₁)
        have hu1 : IsUnit (E''.φ P₁) := IsLocalization.Away.algebraMap_isUnit (E'.φ P₁)
        have hmul_E'' : E''.φ (P₁ * P₂) = E''.φ P₁ * E''.φ P₂ := map_mul E''.φ P₁ P₂
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ P₁)),
            (∀ k : Fin 2, (finCons (E''.φ (Polynomial.C (Polynomial.C a))) (E''.φ ∘ ![P₂])) k ∈ p.asIdeal) ↔
            (∀ k : Fin 2, (awayMap (E'.φ P₁) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k; fin_cases k
            · exact h 0
            · change E''.φ (P₁ * P₂) ∈ p.asIdeal
              rw [hmul_E'']; exact p.asIdeal.mul_mem_left _ (h 1)
          · intro h k; fin_cases k
            · exact h 0
            · have hm : E''.φ P₁ * E''.φ P₂ ∈ p.asIdeal := by
                rw [← hmul_E'']; exact h 1
              exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        refine SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih q₂.natDegree (hdeg ▸ hlt₂) E'' q₂ hq₂_mon hcop₂ rfl ![P₂] ?_ ?_)
        · intro i; fin_cases i
          exact ⟨Polynomial.C (ι₁ b₂), by rw [mul_comm]; exact hΨ₁F_P₂⟩
        · refine ⟨1, ?_⟩
          rw [pow_one]
          have h1 : q₂ = Polynomial.C (ι₁ b₂)⁻¹ * Ψ₁F (![P₂] 0) := by
            change q₂ = Polynomial.C (ι₁ b₂)⁻¹ * Ψ₁F P₂
            rw [hΨ₁F_P₂, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb₂F, map_one, one_mul]
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      · -- On `D(E'.φ P₂)`: `V(a, P₁ * P₂) = V(a, P₁)` → IH for `q₁`.
        change SpecSupportVanishes K (Localization.Away (E'.φ P₂))
          (awayMap (E'.φ P₂) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) 4
        let E'' := E'.localization_away (E'.φ P₂)
        have hu2 : IsUnit (E''.φ P₂) := IsLocalization.Away.algebraMap_isUnit (E'.φ P₂)
        have hmul_E'' : E''.φ (P₁ * P₂) = E''.φ P₁ * E''.φ P₂ := map_mul E''.φ P₁ P₂
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ P₂)),
            (∀ k : Fin 2, (finCons (E''.φ (Polynomial.C (Polynomial.C a))) (E''.φ ∘ ![P₁])) k ∈ p.asIdeal) ↔
            (∀ k : Fin 2, (awayMap (E'.φ P₂) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k; fin_cases k
            · exact h 0
            · change E''.φ (P₁ * P₂) ∈ p.asIdeal
              rw [hmul_E'']; exact p.asIdeal.mul_mem_right _ (h 1)
          · intro h k; fin_cases k
            · exact h 0
            · have hm : E''.φ P₁ * E''.φ P₂ ∈ p.asIdeal := by
                rw [← hmul_E'']; exact h 1
              exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        refine SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih q₁.natDegree (hdeg ▸ hlt₁) E'' q₁ hq₁_mon hcop₁ rfl ![P₁] ?_ ?_)
        · intro i; fin_cases i
          exact ⟨Polynomial.C (ι₁ b₁), by rw [mul_comm]; exact hΨ₁F_P₁⟩
        · refine ⟨1, ?_⟩
          rw [pow_one]
          have h1 : q₁ = Polynomial.C (ι₁ b₁)⁻¹ * Ψ₁F (![P₁] 0) := by
            change q₁ = Polynomial.C (ι₁ b₁)⁻¹ * Ψ₁F P₁
            rw [hΨ₁F_P₁, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb₁F, map_one, one_mul]
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

private lemma specSupportVanishes_etale3_level1_irred_step {K₁ : Type u} [Field K₁] [CharZero K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C a) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have : CharZero F₁ := charZero_of_ringHom (ι₁.comp Polynomial.C)
  let J : Ideal F₁[X] := Ideal.span (Set.range fun i => Ψ₁F (fs i))
  obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hndvd
    have hmem : Ψ₁F (fs i₀) ∈ Ideal.span ({0} : Set F₁[X]) := by
      rw [← h0]; change Ψ₁F (fs i₀) ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i₀, rfl⟩
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    have h1 : Ψ₁ (fs i₀) = 0 := by
      apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] F₁)
      rw [Polynomial.map_zero]; exact hmem
    exact hi₀ ((dvd_CC_iff_map_eq_zero_of_ker π₁ hker (fs i₀)).mpr h1)
  obtain ⟨q, Nq, hq_mon, hq_cop, hq_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_ne
  refine specSupportVanishes_etale3_level1_inner ha_mon ha_irr π₁ hπ₁_surj hker q.natDegree
    E q hq_mon hq_cop rfl fs ?_ ⟨Nq, ?_⟩
  · intro i
    have hiJ : Ψ₁F (fs i) ∈ Ideal.span {g0} := by
      change Ψ₁F (fs i) ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [Ideal.mem_span_singleton] at hiJ
    exact hq_dvd.trans hiJ
  · change q ^ Nq ∈ J
    rw [hg0]
    change q ^ Nq ∈ Ideal.span {g0}
    rwa [Ideal.mem_span_singleton]

/-- **Level 1 (étale 3-variable purity):** `V(C (C a₀), fs…)` vanishes below degree 4 whenever
`a₀ : Poly1 K` is nonzero and no irreducible factor of `a₀` divides every `fs i`. -/
theorem specSupportVanishes_etale3_level1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4 := by
  classical
  obtain ⟨a, N, ha_mon, ha_cop, ha_dvd, ha₀_dvd, _hdeg_le⟩ := exists_sqfreePart a₀ ha₀
  have hndvd_a : ∀ r : Poly1 K, Irreducible r → r ∣ a →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i) :=
    fun r hr hd => hndvd r hr (hd.trans ha_dvd)
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 1), (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 1), (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h k
      refine Fin.cases ?_ (fun i => h i.succ) k
      obtain ⟨w, hw⟩ := ha_dvd
      change E.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal
      rw [hw, Polynomial.C_mul, Polynomial.C_mul, map_mul]
      exact p.asIdeal.mul_mem_right _ (h 0)
    · intro h k
      refine Fin.cases ?_ (fun i => h i.succ) k
      obtain ⟨w, hw⟩ := ha₀_dvd
      have hpow : (E.φ (Polynomial.C (Polynomial.C a))) ^ N ∈ p.asIdeal := by
        rw [← map_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, hw,
          Polynomial.C_mul, Polynomial.C_mul, map_mul]
        exact p.asIdeal.mul_mem_right _ (h 0)
      exact p.isPrime.mem_of_pow_mem N hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  clear ha₀ ha_dvd ha₀_dvd hndvd hzl _hdeg_le a₀ N
  induction hd : a.natDegree using Nat.strong_induction_on generalizing R a with
  | h d ih =>
    rcases monic_separable_split ha_mon ha_cop with hdeg0 | ha_irr |
      ⟨a₁, a₂, ha₁_mon, ha₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_mon hdeg0
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : E.φ (Polynomial.C (Polynomial.C a)) = 1 := by rw [ha1, map_one, map_one, map_one]
      rw [← h0]; exact Ideal.subset_span ⟨0, rfl⟩
    · have : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha_irr
      let fK₁ : Field (Poly1 K ⧸ Ideal.span {a}) := Ideal.Quotient.field (Ideal.span {a})
      have hcK₁ : @CharZero (Poly1 K ⧸ Ideal.span {a}) fK₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (Poly1 K ⧸ Ideal.span {a}) _ _ fK₁
          ((Ideal.Quotient.mk (Ideal.span {a})).comp Polynomial.C)
      exact @specSupportVanishes_etale3_level1_irred_step K _ _ (Poly1 K ⧸ Ideal.span {a})
        fK₁ hcK₁ a ha_mon ha_irr (Ideal.Quotient.mk (Ideal.span {a}))
        Ideal.Quotient.mk_surjective (Ideal.mk_ker) R _ _ E m fs (hndvd_a a ha_irr dvd_rfl)
    · have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs))) ⊔
          Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₁)),
            E.φ (Polynomial.C (Polynomial.C a₂))]) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₁)) +
            E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₂)) = 1 := by
          have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₁ + v * a₂))) = 1 := by
            rw [huv, map_one, map_one, map_one]
          simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        rw [← h1]
        exact Ideal.mem_sup_right (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover
        ![E.φ (Polynomial.C (Polynomial.C a₁)), E.φ (Polynomial.C (Polynomial.C a₂))] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₁))))
          (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4
        let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C a₁)))
        have hu1 : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₁))) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C a₁)))
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₁)))),
            (∀ k : Fin (m + 1), (finCons (E'.φ (Polynomial.C (Polynomial.C a₂))) (E'.φ ∘ fs)) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 1), (algebraMap R _ ∘
              finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            change E'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod, Polynomial.C_mul, Polynomial.C_mul, map_mul]
            exact p.asIdeal.mul_mem_left _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            have hm : E'.φ (Polynomial.C (Polynomial.C a₁)) * E'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by
              rw [← map_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hprod]
              exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih a₂.natDegree (hd ▸ hlt₂) E' a₂ ha₂_mon hcop₂
            (fun r hr hr2 => hndvd_a r hr (hr2.trans ⟨a₁, by rw [hprod, mul_comm]⟩)) rfl)
      · change SpecSupportVanishes K (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₂))))
          (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4
        let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C a₂)))
        have hu2 : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₂))) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C a₂)))
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₂)))),
            (∀ k : Fin (m + 1), (finCons (E'.φ (Polynomial.C (Polynomial.C a₁))) (E'.φ ∘ fs)) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 1), (algebraMap R _ ∘
              finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            change E'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod, Polynomial.C_mul, Polynomial.C_mul, map_mul]
            exact p.asIdeal.mul_mem_right _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            have hm : E'.φ (Polynomial.C (Polynomial.C a₁)) * E'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by
              rw [← map_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hprod]
              exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih a₁.natDegree (hd ▸ hlt₁) E' a₁ ha₁_mon hcop₁
            (fun r hr hr1 => hndvd_a r hr (hr1.trans ⟨a₂, hprod⟩)) rfl)

end Level1Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Level1Bundle.{u} where
  specSupportVanishes_etale3_level1 := FptCech.specSupportVanishes_etale3_level1

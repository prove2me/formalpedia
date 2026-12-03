-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel0a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:52:59.82727+00:00
-- url     : https://prove2.me/submissions/12279a46-344c-4853-a9ae-810b9ea47f80

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamLevel0aProof

variable {K : Type u} [Field K] [CharZero K]

lemma ramified_level0_irred {K₁ K₂ : Type u} [Field K₁] [Field K₂] [CharZero K₂]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (hb₀_irr : Irreducible (b₀.map π₁))
    (q₂ : K₁[X] →+* K₂) (hq₂_surj : Function.Surjective q₂)
    (hker_q₂ : RingHom.ker q₂ = Ideal.span {b₀.map π₁})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  let π₂ : Poly2 K →+* K₂ := q₂.comp (Polynomial.mapRingHom π₁)
  have hπ₂_surj : Function.Surjective π₂ :=
    hq₂_surj.comp (Polynomial.map_surjective π₁ hπ₁_surj)
  have hker₂ : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_pair]
    change q₂ (p.map π₁) = 0 ↔ _
    rw [← RingHom.mem_ker, hker_q₂, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨W, hW⟩ := Polynomial.map_surjective π₁ hπ₁_surj w
      let diff : Poly2 K := p - b₀ * W
      have hdiff0 : diff.map π₁ = 0 := by
        dsimp only [diff]
        rw [Polynomial.map_sub, Polynomial.map_mul, hW, hw, sub_self]
      have hcoeff : ∀ n : ℕ, ∃ c : Poly1 K, diff.coeff n = a₀ * c := fun n => by
        have hn : (diff.map π₁).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cf hcf using hcoeff
      let U : Poly2 K := ∑ n ∈ diff.support, Polynomial.monomial n (cf n)
      have hdiff_eq : diff = U * Polynomial.C a₀ := by
        refine poly_ext fun n => ?_
        rw [Polynomial.coeff_mul_C]
        have hsum : U.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (cf i)).coeff n :=
          Polynomial.finsetSum_coeff _ _ _
        rw [hsum]
        simp_rw [Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' diff.support n]
        by_cases hn : n ∈ diff.support
        · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcf n]
        · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
      exact ⟨U, W, by dsimp only [diff] at hdiff_eq; linear_combination -hdiff_eq⟩
    · rintro ⟨u, v, huv⟩
      have ha0 : π₁ a₀ = 0 := by rw [← RingHom.mem_ker, hker₁]; exact Ideal.subset_span rfl
      refine ⟨v.map π₁, ?_⟩
      rw [← huv, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ha0, map_zero, mul_zero, zero_add, mul_comm]
  by_cases hh0 : h.map π₂ = 0
  · -- `h.map π₂ = 0` ⇒ `h'.map π₂ = 0` ⇒ `h' ∈ (C (C a₀), C b₀)` ⇒ empty locus!
    have hh'0 : h.derivative.map π₂ = 0 := by rw [← Polynomial.derivative_map, hh0, Polynomial.derivative_zero]
    have hmem : h.derivative.map π₂ ∈ Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₂) := by
      rw [hh'0]; exact Ideal.zero_mem _
    obtain ⟨W₁, W₂, _, hEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ Fin.elim0 h.derivative hmem
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hEq
    refine SpecSupportVanishes.of_one_mem ?_
    have hh'_eq : D.φ h.derivative =
        D.φ W₁ * D.φ (Polynomial.C (Polynomial.C a₀)) + D.φ W₂ * D.φ (Polynomial.C b₀) := by
      have h0 := congrArg D.φ hEq
      simpa only [map_add, map_mul] using h0
    have hin : D.φ h.derivative ∈ Ideal.span (Set.range
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) := by
      rw [hh'_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    exact Ideal.eq_top_of_isUnit_mem _ hin D.h_deriv_unit ▸ Submodule.mem_top
  · -- `h.map π₂ ≠ 0`: split `sqfreePart (h.map π₂) = d₁ * q₁` relative to `gcd (fs.map π₂)`.
    let J : Ideal K₂[X] := Ideal.span (Set.range fun i => (fs i).map π₂)
    obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
    obtain ⟨d₁, q₁, N, _, _, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ := sqfree_gcd_split hh0 g0
    have hsurj3 : Function.Surjective (Polynomial.mapRingHom π₂) :=
      Polynomial.map_surjective π₂ hπ₂_surj
    obtain ⟨D₁, hD₁⟩ := hsurj3 d₁
    obtain ⟨Q₁, hQ₁⟩ := hsurj3 q₁
    have hD₁_map : D₁.map π₂ = d₁ := hD₁
    have hQ₁_map : Q₁.map π₂ = q₁ := hQ₁
    -- 1. `IsCoprime d₁ q₁` ⇒ `1 = W₁ * C(C a₀) + W₂ * C b₀ + U₁ * D₁ + V₁ * Q₁`.
    have h1_dq : (1 : Poly3 K).map π₂ ∈ Ideal.span (Set.range fun i : Fin 2 => (![D₁, Q₁] i).map π₂) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [Polynomial.map_one, ← huv]
      have h0 : (![D₁, Q₁] 0).map π₂ = d₁ := hD₁_map
      have h1 : (![D₁, Q₁] 1).map π₂ = q₁ := hQ₁_map
      rw [← h0, ← h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨W₁a, W₁b, U₁, hEq_dq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ ![D₁, Q₁] 1 h1_dq
    rw [Fin.sum_univ_two] at hEq_dq
    -- 2. `IsCoprime q₁ g0` ⇒ `1 = W₂a * C(C a₀) + W₂b * C b₀ + U₂ * Q₁ + ∑ V₂ i * fs i`.
    have h1_qg : (1 : Poly3 K).map π₂ ∈
        Ideal.span (Set.range fun k : Fin (m + 1) => (finCons Q₁ fs k).map π₂) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [Polynomial.map_one, ← huv]
      have hQ : (finCons Q₁ fs 0).map π₂ = q₁ := hQ₁_map
      have hgJ : g0 ∈ J := by rw [hg0]; exact Ideal.subset_span rfl
      have hJle : J ≤ Ideal.span (Set.range fun k : Fin (m + 1) => (finCons Q₁ fs k).map π₂) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i.succ, rfl⟩
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (hQ ▸ Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (hJle hgJ))
    obtain ⟨W₂a, W₂b, U₂, hEq_qg⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ (finCons Q₁ fs) 1 h1_qg
    -- 3. `d₁ ∣ g0 ∣ fs i mod π₂` ⇒ `fs i = W₃a i * C(C a₀) + W₃b i * C b₀ + V₃ i * D₁`.
    have hfs_D₁ : ∀ i : Fin m, ∃ W₃a W₃b V₃ : Poly3 K,
        fs i = W₃a * Polynomial.C (Polynomial.C a₀) + W₃b * Polynomial.C b₀ + V₃ * D₁ := fun i => by
      have hiJ : (fs i).map π₂ ∈ Ideal.span {g0} := by
        change _ ∈ K₂[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.mem_span_singleton] at hiJ
      obtain ⟨w, hw⟩ := hd₁_g.trans hiJ
      have hmem : (fs i).map π₂ ∈ Ideal.span (Set.range fun _ : Fin 1 => D₁.map π₂) := by
        rw [hw, mul_comm, ← hD₁_map]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      obtain ⟨Wa, Wb, U, hEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ (fun _ : Fin 1 => D₁) (fs i) hmem
      refine ⟨Wa, Wb, U 0, ?_⟩; simpa [Fin.sum_univ_one] using hEq
    choose W₃a W₃b V₃ hEq_fs using hfs_D₁
    -- 4. `h.map π₂ ∣ (d₁ * q₁)^N` ⇒ `(D₁ * Q₁)^N = W₄a * C(C a₀) + W₄b * C b₀ + V₄ * h`.
    have hDQ_mem : ((D₁ * Q₁) ^ N).map π₂ ∈ Ideal.span (Set.range fun _ : Fin 1 => h.map π₂) := by
      rw [Polynomial.map_pow, Polynomial.map_mul, hD₁_map, hQ₁_map]
      obtain ⟨w, hw⟩ := hh_dvd
      rw [hw, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨W₄a, W₄b, U₄, hEq_DQ⟩ :=
      lift_poly3_level0 π₂ hπ₂_surj hker₂ (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hEq_DQ
    -- Cover `Spec R` by `D(D.φ D₁)` and `D(D.φ Q₁)`.
    have hcov : (1 : R) ∈
        Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) ⊔
        Ideal.span (Set.range ![D.φ D₁, D.φ Q₁]) := by
      have h1_R : (1 : R) = D.φ W₁a * D.φ (Polynomial.C (Polynomial.C a₀)) +
          D.φ W₁b * D.φ (Polynomial.C b₀) + (D.φ (U₁ 0) * D.φ D₁ + D.φ (U₁ 1) * D.φ Q₁) := by
        have h0 := congrArg D.φ hEq_dq
        simpa only [map_one, map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] using h0
      rw [h1_R]
      exact Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        (Ideal.add_mem _
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
    refine SpecSupportVanishes.of_cover ![D.φ D₁, D.φ Q₁] hcov fun j => ?_
    fin_cases j
    · -- On `D(D.φ D₁)`: `Q₁` vanishes on `V(a₀, b₀, u, fs)` and `1 ∈ (a₀, b₀, Q₁, fs)` ⇒ empty!
      change SpecSupportVanishes K (Localization.Away (D.φ D₁))
        (awayMap (D.φ D₁) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
      let D' := D.localization_away (D.φ D₁)
      have hD₁_u : IsUnit (D'.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D.φ D₁)
      have hDQ_D' : (D'.φ D₁ * D'.φ Q₁) ^ N =
          D'.φ W₄a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₄b * D'.φ (Polynomial.C b₀) + D'.φ (U₄ 0) * D'.φ h := by
        have h0 := congrArg D'.φ hEq_DQ
        simpa only [map_add, map_mul, map_pow] using h0
      have h1_qg_D' : (1 : Localization.Away (D.φ D₁)) =
          D'.φ W₂a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₂b * D'.φ (Polynomial.C b₀) +
          (D'.φ (U₂ 0) * D'.φ Q₁ + ∑ i : Fin m, D'.φ (U₂ i.succ) * D'.φ (fs i)) := by
        have h0 := congrArg D'.φ hEq_qg
        rw [Fin.sum_univ_succ] at h0
        simpa only [map_one, map_add, map_mul, map_sum, finCons, Fin.cons_zero, Fin.cons_succ] using h0
      have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D.φ D₁)),
          (∀ k : Fin 1, (![(1 : Localization.Away (D.φ D₁))] k) ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 3), (awayMap (D.φ D₁) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D.φ (Polynomial.C b₀))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
        · intro hall k
          fin_cases k
          have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (hall 2)
          have hpow : (D'.φ D₁ * D'.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hDQ_D']
            exact p.asIdeal.add_mem
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
                (p.asIdeal.mul_mem_left _ (hall 1)))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hprod_in : D'.φ D₁ * D'.φ Q₁ ∈ p.asIdeal := p.isPrime.mem_of_pow_mem N hpow
          have hQ₁_in : D'.φ Q₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hprod_in).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
          change (1 : Localization.Away (D.φ D₁)) ∈ p.asIdeal
          rw [h1_qg_D']
          exact p.asIdeal.add_mem
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
              (p.asIdeal.mul_mem_left _ (hall 1)))
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
              (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hall i.succ.succ.succ)))
      exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
        (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))
    · -- On `D(D.φ Q₁)`: `V(a₀, b₀, u, fs) = V(a₀, b₀, u)` → smooth codim-3 CI!
      change SpecSupportVanishes K (Localization.Away (D.φ Q₁))
        (awayMap (D.φ Q₁) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
      let D' := D.localization_away (D.φ Q₁)
      have hQ₁_u : IsUnit (D'.φ Q₁) := IsLocalization.Away.algebraMap_isUnit (D.φ Q₁)
      have hDQ_D' : (D'.φ D₁ * D'.φ Q₁) ^ N =
          D'.φ W₄a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₄b * D'.φ (Polynomial.C b₀) + D'.φ (U₄ 0) * D'.φ h := by
        have h0 := congrArg D'.φ hEq_DQ
        simpa only [map_add, map_mul, map_pow] using h0
      have hfs_D' : ∀ i : Fin m, D'.φ (fs i) =
          D'.φ (W₃a i) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ (W₃b i) * D'.φ (Polynomial.C b₀) + D'.φ (V₃ i) * D'.φ D₁ := fun i => by
        have h0 := congrArg D'.φ (hEq_fs i)
        simpa only [map_add, map_mul] using h0
      have hzl : ∀ p : PrimeSpectrum (Localization.Away (D.φ Q₁)),
          (∀ k : Fin 3, ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀),
            D'.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 3), (awayMap (D.φ Q₁) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D.φ (Polynomial.C b₀))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h3 k
          refine Fin.cases (h3 0) (fun k₁ => Fin.cases (h3 1) (fun k₂ => Fin.cases (h3 2) (fun i => ?_) k₂) k₁) k
          have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (h3 2)
          have hpow : (D'.φ D₁ * D'.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hDQ_D']
            exact p.asIdeal.add_mem
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
                (p.asIdeal.mul_mem_left _ (h3 1)))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hD₁_in : D'.φ D₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
          change D'.φ (fs i) ∈ p.asIdeal
          rw [hfs_D' i]
          exact p.asIdeal.add_mem
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.mul_mem_left _ (h3 1)))
            (p.asIdeal.mul_mem_left _ hD₁_in)
        · intro hall k; fin_cases k
          · exact hall 0
          · exact hall 1
          · exact hall 2
      refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
      -- Permutable regularity of `![C (C a₀), C b₀, h]` in `Poly3 K` via `of_three_pairs`.
      have hreg3 : IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h] := by
        have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, Polynomial.map_zero])
        have ha₀_prime : Prime (Polynomial.C (Polynomial.C a₀) : Poly3 K) :=
          prime_C_of_irreducible (prime_C_of_irreducible ha₀_irr).irreducible
        have hb₀_irr2 : Irreducible b₀ := irreducible_poly2_of_monic_map_irreducible hb₀_mon π₁ hb₀_irr
        have hb₀_prime : Prime (Polynomial.C b₀ : Poly3 K) := prime_C_of_irreducible hb₀_irr2
        have ha_ndvd : ¬(Polynomial.C (Polynomial.C a₀) ∣ h) := fun ⟨w, hw⟩ => by
          have ha_ker : π₂ (Polynomial.C a₀) = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, ha_ker, map_zero, zero_mul])
        have hb_ndvd : ¬(Polynomial.C b₀ ∣ h) := fun ⟨w, hw⟩ => by
          have hb_ker : π₂ b₀ = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, hb_ker, map_zero, zero_mul])
        refine IsPermRegular.of_three_pairs (permReg_poly3_y0_y1 ha₀_mon.ne_zero hb₀_mon)
          (IsPermRegular.of_isRelPrime ha₀_prime.ne_zero hh_ne (isRelPrime_of_prime_not_dvd ha₀_prime ha_ndvd))
          (IsPermRegular.of_isRelPrime hb₀_prime.ne_zero hh_ne (isRelPrime_of_prime_not_dvd hb₀_prime hb_ndvd))
          (fun z u v huv => ?_)
        have hmul0 : (h * z).map π₂ = 0 := by
          have h0 : (h * z).map π₂ = (u * Polynomial.C (Polynomial.C a₀) + v * Polynomial.C b₀).map π₂ := by
            rw [huv]
          have ha_ker : π₂ (Polynomial.C a₀) = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          have hb_ker : π₂ b₀ = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          rw [h0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_C, ha_ker, hb_ker, map_zero, mul_zero, mul_zero, add_zero]
        rw [Polynomial.map_mul] at hmul0
        have hz0 : z.map π₂ = 0 := (mul_eq_zero.mp hmul0).resolve_left hh0
        have hmem0 : z.map π₂ ∈ Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₂) := by
          rw [hz0]; exact Ideal.zero_mem _
        obtain ⟨Wa, Wb, _, hzEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ Fin.elim0 z hmem0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hzEq
        exact ⟨Wa, Wb, hzEq⟩
      -- Cover by `D(C (C a₀') * C b₀')` using separability of `a₀` and `b₀ mod a₀`.
      let d_jac : Poly3 K := Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b₀.derivative
      have hcov_jac : (1 : Localization.Away (D.φ Q₁)) ∈
          Ideal.span (Set.range ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀),
            D'.ψ CyclicAffine3.uGen]) ⊔
          Ideal.span (Set.range ![D'.φ d_jac]) := by
        let Ibase := Ideal.span (Set.range ![D'.φ (Polynomial.C (Polynomial.C a₀)),
          D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen])
        have ha'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {D'.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
          obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative ha₀_irr
          have h1 : D'.φ (Polynomial.C (Polynomial.C u)) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
              D'.φ (Polynomial.C (Polynomial.C v)) * D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
            have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
          rw [← h1]
          exact Submodule.add_mem_sup
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        have hb'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {D'.φ (Polynomial.C b₀.derivative)} := by
          have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
          obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative hb₀_irr
          have hb'_nz : π₂ b₀.derivative ≠ 0 := by
            intro h0
            have h1 : q₂ (b₀.map π₁).derivative = 0 := by
              rw [Polynomial.derivative_map]; exact h0
            have hb_ker : q₂ (b₀.map π₁) = 0 := by
              rw [← RingHom.mem_ker, hker_q₂]; exact Ideal.subset_span rfl
            have hq1 : q₂ 1 = 0 := by
              rw [← huv, map_add, map_mul, map_mul, hb_ker, h1, mul_zero, mul_zero, add_zero]
            rw [map_one] at hq1
            exact one_ne_zero hq1
          obtain ⟨V, hV⟩ := hπ₂_surj (π₂ b₀.derivative)⁻¹
          have hker_mem : 1 - V * b₀.derivative ∈ RingHom.ker π₂ := by
            rw [RingHom.mem_ker, map_sub, map_one, map_mul, hV, inv_mul_cancel₀ hb'_nz, sub_self]
          rw [hker₂, Ideal.mem_span_pair] at hker_mem
          obtain ⟨Wa, Wb, hWab⟩ := hker_mem
          have h1eq : (1 : Poly2 K) = Wa * Polynomial.C a₀ + Wb * b₀ + V * b₀.derivative := by
            linear_combination -hWab
          have h1R : (1 : Localization.Away (D.φ Q₁)) =
              D'.φ (Polynomial.C Wa) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
              D'.φ (Polynomial.C Wb) * D'.φ (Polynomial.C b₀) +
              D'.φ (Polynomial.C V) * D'.φ (Polynomial.C b₀.derivative) := by
            have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) h1eq
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
          rw [h1R]
          exact Ideal.add_mem _
            (Ideal.add_mem _
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
        have hprod1 := one_mem_sup_span_mul Ibase ha'mem hb'mem
        have hdj : D'.φ d_jac = D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            D'.φ (Polynomial.C b₀.derivative) := map_mul D'.φ _ _
        have hrange : Set.range ![D'.φ d_jac] =
            ({D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) * D'.φ (Polynomial.C b₀.derivative)} : Set _) := by
          ext x
          simp only [Set.mem_range, Matrix.cons_val_fin_one, Set.mem_singleton_iff, hdj]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
        rwa [hrange]
      refine SpecSupportVanishes.of_cover ![D'.φ d_jac] hcov_jac fun k => ?_
      fin_cases k
      change SpecSupportVanishes K (Localization.Away (D'.φ d_jac))
        (awayMap (D'.φ d_jac) ∘
          ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ d_jac)
      have hd_u : IsUnit (D''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (D'.φ d_jac)
      have hmul_u : IsUnit (D''.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
          D''.φ (Polynomial.C b₀.derivative)) := by
        have hdj : D''.φ d_jac = D''.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            D''.φ (Polynomial.C b₀.derivative) := map_mul D''.φ _ _
        rwa [hdj] at hd_u
      have hfun : (awayMap (D'.φ d_jac) ∘
          ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen]) =
          ![D''.φ (Polynomial.C (Polynomial.C a₀)), D''.φ (Polynomial.C b₀), D''.ψ CyclicAffine3.uGen] := by
        funext i; fin_cases i <;> rfl
      rw [hfun]
      exact D''.vanish_y0_y1_u hreg3 (isUnit_of_mul_isUnit_left hmul_u)
        (isUnit_of_mul_isUnit_right hmul_u)

end RamLevel0aProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamLevel0aBundle.{u} where
  ramified_level0_irred := FptCech.ramified_level0_irred

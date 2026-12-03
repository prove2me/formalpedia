-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveLoc
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:46:04.122511+00:00
-- url     : https://prove2.me/submissions/53ee7882-43c7-4f7d-ab32-63e2280da949

import Definitions.hex_73.hex_6d.Def_HodgeComputerFPT_PurityGlobal_CurveAlg
import Definitions.hex_49.hex_a6.Def_HodgeComputerFormal_CechDeRham_Local
import Theorems.hex_26.hex_6e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveDvr

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham FptNormContactMap FptNormContactSeed FptPurityBadLocus

namespace FptPurityGlobal

private lemma isIntegral_K_of_derL_eq_zero {x : LGamma} (hx : derL x = 0) :
    IsIntegral K x :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr).isIntegral_K_of_derL_eq_zero hx

private lemma kaehler_atPrime_cyclic {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (ϖ : Localization.AtPrime p) (hϖ : Irreducible ϖ) :
    ∀ ω : KaehlerDifferential K (Localization.AtPrime p),
      ∃ c : Localization.AtPrime p, ω = c • KaehlerDifferential.D K (Localization.AtPrime p) ϖ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr).kaehler_atPrime_cyclic p hp hp0 ϖ hϖ

private def atPrimeToFrac {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] : Localization.AtPrime p →ₐ[K] L :=
  let hu : ∀ y : p.primeCompl, IsUnit (algebraMap A L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors y.2))
        (IsFractionRing.injective A L (h0.trans (map_zero _).symm))
  { __ := IsLocalization.lift hu
    commutes' := fun c => by
      change IsLocalization.lift hu (algebraMap A (Localization.AtPrime p) (algebraMap K A c)) =
        algebraMap K L c
      rw [IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply K A L] }

private lemma atPrimeToFrac_algebraMap {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] (a : A) :
    atPrimeToFrac (L := L) p (algebraMap A (Localization.AtPrime p) a) = algebraMap A L a :=
  IsLocalization.lift_eq _ a

private lemma atPrimeToFrac_injective {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] :
    Function.Injective (atPrimeToFrac (L := L) p) := by
  intro x y hxy
  let Ov := Localization.AtPrime p
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  dsimp only at hxy ⊢
  have h1 := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov a₁ s₁)
  have h2 := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov a₂ s₂)
  rw [map_mul, atPrimeToFrac_algebraMap, atPrimeToFrac_algebraMap] at h1 h2
  have heq : algebraMap A L (a₁ * s₂.1) = algebraMap A L (a₂ * s₁.1) := by
    rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap A Ov) (by
    have := IsFractionRing.injective A L heq
    change s₂.1 * a₁ = s₁.1 * a₂
    rw [mul_comm, mul_comm s₁.1, this])

private lemma der_uniformizer_ne_zero {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x)
    (p : Ideal A) (hp : p.IsPrime) (_hp0 : p ≠ ⊥)
    (ϖ : Localization.AtPrime p) (hϖ : Irreducible ϖ) :
    der (atPrimeToFrac (L := L) p ϖ) ≠ 0 := by
  intro h0
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  have hov_inj : Function.Injective (atPrimeToFrac (L := L) p) := atPrimeToFrac_injective p
  have hint : IsIntegral K (atPrimeToFrac (L := L) p ϖ) := hker_der _ h0
  let P : Polynomial K := minpoly K (atPrimeToFrac (L := L) p ϖ)
  have hP_irr : Irreducible P := minpoly.irreducible hint
  have hP_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) P = 0 :=
    minpoly.aeval K (atPrimeToFrac (L := L) p ϖ)
  have hP0_ne : P.coeff 0 ≠ 0 := by
    intro h0'
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0'
    have hq_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) q = 0 := by
      rw [hq, map_mul, Polynomial.aeval_X] at hP_ev
      have hϖL : atPrimeToFrac (L := L) p ϖ ≠ 0 :=
        fun hz => hϖ.ne_zero (hov_inj (hz.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hP_ev).resolve_left hϖL
    have hq_ne : q ≠ 0 := fun hz => hP_irr.ne_zero (by rw [hq, hz, mul_zero])
    let q₁ : Polynomial K := Polynomial.C q.leadingCoeff⁻¹ * q
    have hq₁_monic : q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
    have hq₁_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) q₁ = 0 := by
      rw [map_mul, hq_ev, mul_zero]
    have hlt : q₁.degree < P.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)),
        zero_add, hq, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hq_ne]
      have h1 : (1 : WithBot ℕ) + (q.natDegree : WithBot ℕ) = ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
        rw [Nat.add_comm]; norm_cast
      rw [h1]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self q.natDegree)
    exact absurd hlt (not_lt_of_ge (minpoly.min K (atPrimeToFrac (L := L) p ϖ) hq₁_monic hq₁_ev))
  have hP_Ov : Polynomial.aeval ϖ P = 0 := by
    apply hov_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply (atPrimeToFrac (L := L) p), hP_ev]
  have hsum := Polynomial.aeval_eq_sum_range (p := P) ϖ
  rw [hP_Ov, Finset.sum_range_succ'] at hsum
  have hmem : algebraMap K Ov (P.coeff 0) ∈ Ideal.span ({ϖ} : Set Ov) := by
    have hneg : algebraMap K Ov (P.coeff 0) =
        -(∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) • ϖ ^ (i + 1)) := by
      have h1 : algebraMap K Ov (P.coeff 0) +
          ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) • ϖ ^ (i + 1) = 0 := by
        simpa [Algebra.smul_def, add_comm] using hsum.symm
      exact eq_neg_of_add_eq_zero_left h1
    rw [hneg]
    apply Submodule.neg_mem
    apply Ideal.sum_mem
    intro i _
    rw [pow_succ, Algebra.smul_def, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hunit : IsUnit (algebraMap K Ov (P.coeff 0)) :=
    (isUnit_iff_ne_zero.mpr hP0_ne).map (algebraMap K Ov)
  have htop := Ideal.eq_top_of_isUnit_mem _ hmem hunit
  exact hϖ.not_isUnit (Ideal.span_singleton_eq_top.mp htop)

/-- Fact B: `kaehlerMap (A → L)` is injective on any Dedekind domain `A` finite over `K[t]`. -/
lemma kaehlerMap_injective_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x) :
    Function.Injective (kaehlerMap (IsScalarTower.toAlgHom K A L)) := by
  rw [injective_iff_map_eq_zero]
  intro η hη0
  let I : Ideal A :=
    { carrier := {s : A | s • η = 0}
      add_mem' := fun ha hb => by show (_ + _) • η = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := by show (0 : A) • η = 0; rw [zero_smul]
      smul_mem' := fun r _ hx => by show (r * _) • η = 0; rw [mul_smul, hx, smul_zero] }
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨p, hp_max, hIp⟩ := Ideal.exists_le_maximal I hne
    have hp : p.IsPrime := hp_max.isPrime
    by_cases hp0 : p = ⊥
    · have hAfield : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => by
        have ha_not : a ∉ p := by rw [hp0]; exact ha
        have htop : Ideal.span {a} = ⊤ := by
          by_contra hnt
          have hle' : p ≤ Ideal.span {a} := by rw [hp0]; exact bot_le
          exact ha_not ((hp_max.eq_of_le hnt hle') ▸ Ideal.subset_span rfl)
        exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (by rw [htop]; trivial))
      have hbij : Function.Bijective (algebraMap A L) := by
        refine ⟨IsFractionRing.injective A L, fun y => ?_⟩
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
        dsimp only
        have hus : IsUnit s.1 := hAfield s.1 (nonZeroDivisors.ne_zero s.2)
        refine ⟨a * hus.unit⁻¹.1, ?_⟩
        have hsL : algebraMap A L s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hsL
        rw [IsLocalization.mk'_spec', ← map_mul, mul_comm s.1, mul_assoc, hus.val_inv_mul, mul_one]
      let eAL : A ≃ₐ[K] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A L) hbij
      have h0 : η = 0 := by
        have hcomp : kaehlerMap eAL.symm.toAlgHom (kaehlerMap eAL.toAlgHom η) = η := by
          rw [← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.symm_comp, kaehlerMap_id]; rfl
        rw [← hcomp]
        change kaehlerMap eAL.symm.toAlgHom (kaehlerMap (IsScalarTower.toAlgHom K A L) η) = 0
        rw [hη0, map_zero]
      have h1I : (1 : A) ∈ I := by show (1 : A) • η = 0; rw [one_smul, h0]
      exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p (hIp h1I) isUnit_one)
    · let Ov := Localization.AtPrime p
      have : IsDiscreteValuationRing Ov :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
      let ηv := kaehlerMap (IsScalarTower.toAlgHom K A Ov) η
      obtain ⟨c, hc⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ ηv
      have hcomp : (atPrimeToFrac (L := L) p).comp (IsScalarTower.toAlgHom K A Ov) =
          IsScalarTower.toAlgHom K A L := by
        ext a; exact atPrimeToFrac_algebraMap p a
      have hL0 : kaehlerMap (atPrimeToFrac (L := L) p) ηv = 0 := by
        rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hcomp]; exact hη0
      rw [hc, kaehlerMap_smul, kaehlerMap_D] at hL0
      have hder0 := congrArg der.liftKaehlerDifferential hL0
      rw [map_zero, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at hder0
      have hcL0 : atPrimeToFrac (L := L) p c = 0 :=
        (mul_eq_zero.mp hder0).resolve_right (der_uniformizer_ne_zero der hker_der p hp hp0 ϖ hϖ)
      have hc0 : c = 0 := atPrimeToFrac_injective p (hcL0.trans (map_zero _).symm)
      have hηv0 : ηv = 0 := by rw [hc, hc0, zero_smul]
      have hloc := isLocalizedModule_deRhamModule K A Ov p.primeCompl 1
      have hdeR0 : deRhamMapA K A Ov 1 (deRham1Equiv A η) = deRhamMapA K A Ov 1 0 := by
        rw [map_zero, deRhamMapA_apply, deRhamMap_deRham1Equiv]
        change deRham1Equiv Ov ηv = 0
        rw [hηv0, map_zero]
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl (deRhamMapA K A Ov 1)).mp hdeR0
      change s.1 • deRham1Equiv A η = s.1 • (0 : deRhamModule K A 1) at hs
      rw [smul_zero, ← deRham1Equiv_smul] at hs
      have hsη : s.1 • η = 0 := (deRham1Equiv A).injective (hs.trans (map_zero _).symm)
      exact s.2 (hIp hsη)
  have h1 : (1 : A) ∈ I := by rw [hItop]; trivial
  simpa [I] using h1

/-- Fact A (char-0 DVR no-pole lemma): if `D_L x` comes from a regular 1-form `ω ∈ Ω¹_{A/K}`,
then `x` lies in `A`. -/
lemma no_pole_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x)
    (ω : KaehlerDifferential K A) (x : L)
    (hωx : kaehlerMap (IsScalarTower.toAlgHom K A L) ω = KaehlerDifferential.D K L x) :
    ∃ a : A, algebraMap A L a = x := by
  let J : Ideal A :=
    { carrier := {a : A | ∃ b : A, algebraMap A L b = algebraMap A L a * x}
      add_mem' := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ⟨b₁ + b₂, by rw [map_add, map_add, add_mul, hb₁, hb₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r _ ⟨b, hb⟩ => ⟨r * b, by
        show algebraMap A L (r * b) = algebraMap A L (r * _) * x
        rw [map_mul, map_mul, mul_assoc, hb]⟩ }
  have hJtop : J = ⊤ := by
    by_contra hne
    obtain ⟨p, hp_max, hJp⟩ := Ideal.exists_le_maximal J hne
    have hp : p.IsPrime := hp_max.isPrime
    by_cases hp0 : p = ⊥
    · have hAfield : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => by
        have ha_not : a ∉ p := by rw [hp0]; exact ha
        have htop : Ideal.span {a} = ⊤ := by
          by_contra hnt
          have hle' : p ≤ Ideal.span {a} := by rw [hp0]; exact bot_le
          exact ha_not ((hp_max.eq_of_le hnt hle') ▸ Ideal.subset_span rfl)
        exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (by rw [htop]; trivial))
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
      have hus : IsUnit s.1 := hAfield s.1 (nonZeroDivisors.ne_zero s.2)
      have h1J : (1 : A) ∈ J := ⟨a * hus.unit⁻¹.1, by
        rw [map_one, one_mul]
        have hsL : algebraMap A L s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hsL
        rw [IsLocalization.mk'_spec', ← map_mul, mul_comm s.1, mul_assoc, hus.val_inv_mul, mul_one]⟩
      exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p (hJp h1J) isUnit_one)
    · let Ov := Localization.AtPrime p
      have : IsDiscreteValuationRing Ov :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
      have hx_Ov : ∃ u : Ov, atPrimeToFrac (L := L) p u = x := by
        by_cases hx0 : x = 0
        · exact ⟨0, by rw [map_zero, hx0]⟩
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
        dsimp only at hx0 ⊢
        have hsL : algebraMap A L s.1 ≠ 0 := fun hz =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (hz.trans (map_zero _).symm))
        have ha_ne : a ≠ 0 := fun h => hx0 (by
          have hspec := IsLocalization.mk'_spec' L a s
          have haL : algebraMap A L a = 0 := by rw [h, map_zero]
          rw [haL] at hspec
          exact (mul_eq_zero.mp hspec).resolve_left hsL)
        have haOv_ne : algebraMap A Ov a ≠ 0 := fun h =>
          ha_ne (IsFractionRing.injective A L (by rw [← atPrimeToFrac_algebraMap (L := L) p, h, map_zero, map_zero]))
        have hsOv_ne : algebraMap A Ov s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (by
            rw [← atPrimeToFrac_algebraMap (L := L) p, h, map_zero, map_zero]))
        obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.associated_pow_irreducible haOv_ne hϖ
        obtain ⟨ns, us, hus⟩ := IsDiscreteValuationRing.associated_pow_irreducible hsOv_ne hϖ
        by_cases hle : ns ≤ na
        · refine ⟨ϖ ^ (na - ns) * us.1 * ua⁻¹.1, ?_⟩
          apply mul_left_cancel₀ hsL
          rw [IsLocalization.mk'_spec', ← atPrimeToFrac_algebraMap (L := L) p s.1,
            ← atPrimeToFrac_algebraMap (L := L) p a, ← map_mul]
          congr 1
          have hpow : ϖ ^ ns * ϖ ^ (na - ns) = ϖ ^ na := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          calc algebraMap A Ov s.1 * (ϖ ^ (na - ns) * us.1 * ua⁻¹.1)
              = (algebraMap A Ov s.1 * us.1) * ϖ ^ (na - ns) * ua⁻¹.1 := by ring
            _ = (ϖ ^ ns * ϖ ^ (na - ns)) * ua⁻¹.1 := by rw [hus]
            _ = (algebraMap A Ov a * ua.1) * ua⁻¹.1 := by rw [hpow, ← hua]
            _ = algebraMap A Ov a * (ua.1 * ua⁻¹.1) := by ring
            _ = algebraMap A Ov a := by rw [ua.mul_inv, mul_one]
        · exfalso
          let n : ℕ := ns - na
          have hn_pos : 1 ≤ n := by omega
          let u : Ov := us.1 * ua⁻¹.1
          have hu_unit : IsUnit u := us.isUnit.mul ua⁻¹.isUnit
          have hpole : atPrimeToFrac (L := L) p (ϖ ^ n) * IsLocalization.mk' L a s =
              atPrimeToFrac (L := L) p u := by
            apply mul_left_cancel₀ hsL
            rw [mul_left_comm, IsLocalization.mk'_spec',
              ← atPrimeToFrac_algebraMap (L := L) p s.1, ← atPrimeToFrac_algebraMap (L := L) p a,
              ← map_mul, ← map_mul]
            congr 1
            have hpow : ϖ ^ n * ϖ ^ na = ϖ ^ ns := by rw [← pow_add]; congr 1; omega
            calc ϖ ^ n * algebraMap A Ov a
                = ϖ ^ n * (algebraMap A Ov a * (ua.1 * ua⁻¹.1)) := by rw [ua.mul_inv, mul_one]
              _ = (ϖ ^ n * (algebraMap A Ov a * ua.1)) * ua⁻¹.1 := by ring
              _ = (ϖ ^ n * ϖ ^ na) * ua⁻¹.1 := by rw [hua]
              _ = (algebraMap A Ov s.1 * us.1) * ua⁻¹.1 := by rw [hpow, ← hus]
              _ = algebraMap A Ov s.1 * u := by simp only [u]; ring
          obtain ⟨cω, hcω⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ
            (kaehlerMap (IsScalarTower.toAlgHom K A Ov) ω)
          obtain ⟨cu, hcu⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ (KaehlerDifferential.D K Ov u)
          have hcomp : (atPrimeToFrac (L := L) p).comp (IsScalarTower.toAlgHom K A Ov) =
              IsScalarTower.toAlgHom K A L := by
            ext z; exact atPrimeToFrac_algebraMap p z
          have hder_x : der (IsLocalization.mk' L a s) =
              atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ) := by
            have h1 := congrArg der.liftKaehlerDifferential hωx
            rw [Derivation.liftKaehlerDifferential_comp_D, ← hcomp, kaehlerMap_comp,
              LinearMap.comp_apply, hcω, kaehlerMap_smul, kaehlerMap_D, map_smul,
              Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at h1
            exact h1.symm
          have hder_u : der (atPrimeToFrac (L := L) p u) =
              atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ) := by
            have h1 := congrArg (fun η => der.liftKaehlerDifferential (kaehlerMap (atPrimeToFrac (L := L) p) η)) hcu
            rw [kaehlerMap_D, kaehlerMap_smul, kaehlerMap_D, map_smul,
              Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
              smul_eq_mul] at h1
            exact h1
          have hD_pole := congrArg der hpole
          rw [Derivation.leibniz, map_pow, Derivation.leibniz_pow, hder_x, hder_u] at hD_pole
          simp only [smul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hD_pole
          have hmulL : atPrimeToFrac (L := L) p (ϖ * cu) * der (atPrimeToFrac (L := L) p ϖ) =
              atPrimeToFrac (L := L) p ((n : Ov) * u + ϖ ^ (n + 1) * cω) *
                der (atPrimeToFrac (L := L) p ϖ) := by
            have hpowL : atPrimeToFrac (L := L) p ϖ *
                ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) * der (atPrimeToFrac (L := L) p ϖ) *
                  IsLocalization.mk' L a s) =
                (n : L) * atPrimeToFrac (L := L) p u * der (atPrimeToFrac (L := L) p ϖ) := by
              have hp1 : atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) =
                  atPrimeToFrac (L := L) p (ϖ ^ n) := by
                rw [map_pow, ← pow_succ']; congr 1; omega
              calc atPrimeToFrac (L := L) p ϖ * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                    der (atPrimeToFrac (L := L) p ϖ) * IsLocalization.mk' L a s)
                  = (n : L) * ((atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1)) *
                      IsLocalization.mk' L a s) * der (atPrimeToFrac (L := L) p ϖ) := by ring
                _ = (n : L) * atPrimeToFrac (L := L) p u * der (atPrimeToFrac (L := L) p ϖ) := by
                    rw [hp1, hpole]
            simp only [map_add, map_mul, map_natCast, map_pow, pow_succ]
            calc atPrimeToFrac (L := L) p ϖ * atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ)
                = atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ)) := by ring
              _ = atPrimeToFrac (L := L) p ϖ * ((atPrimeToFrac (L := L) p ϖ) ^ n *
                    (atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ)) +
                    IsLocalization.mk' L a s * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                      der (atPrimeToFrac (L := L) p ϖ))) := by rw [← hD_pole]; ring
              _ = atPrimeToFrac (L := L) p ϖ * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                    der (atPrimeToFrac (L := L) p ϖ) * IsLocalization.mk' L a s) +
                  (atPrimeToFrac (L := L) p ϖ) ^ n * atPrimeToFrac (L := L) p ϖ *
                    atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ) := by ring
              _ = ((n : L) * atPrimeToFrac (L := L) p u +
                    (atPrimeToFrac (L := L) p ϖ) ^ n * atPrimeToFrac (L := L) p ϖ *
                      atPrimeToFrac (L := L) p cω) * der (atPrimeToFrac (L := L) p ϖ) := by
                  rw [hpowL]; ring
          have hEqOv : ϖ * cu = (n : Ov) * u + ϖ ^ (n + 1) * cω :=
            atPrimeToFrac_injective p
              (mul_right_cancel₀ (der_uniformizer_ne_zero der hker_der p hp hp0 ϖ hϖ) hmulL)
          have hdvd_nu : ϖ ∣ (n : Ov) * u := ⟨cu - ϖ ^ n * cω, by rw [mul_sub, hEqOv, pow_succ']; ring⟩
          have hn_unit : IsUnit (n : Ov) := by
            have hne : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have h1 : (n : Ov) = algebraMap K Ov (n : K) := by rw [map_natCast]
            rw [h1]
            exact (isUnit_iff_ne_zero.mpr hne).map (algebraMap K Ov)
          exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd_nu (hn_unit.mul hu_unit))
      obtain ⟨u, hu⟩ := hx_Ov
      obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl u
      dsimp only at hu
      have hsJ : s.1 ∈ J := ⟨b, by
        have hspec := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov b s)
        rw [map_mul, atPrimeToFrac_algebraMap, atPrimeToFrac_algebraMap, hu] at hspec
        exact hspec.symm⟩
      exact s.2 (hJp hsJ)
  have h1 : (1 : A) ∈ J := by rw [hJtop]; trivial
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by rwa [map_one, one_mul] at ha⟩

lemma isIntegral_K_of_derLInf_eq_zero {y : LGammaInf} (hy : derLInf y = 0) :
    IsIntegral K y := by
  have h0 : derL (lGammaAlgEquivInf.symm y) = 0 :=
    lGammaAlgEquivInf.injective (hy.trans (map_zero _).symm)
  obtain ⟨P, hP_monic, hP_ev⟩ := isIntegral_K_of_derL_eq_zero h0
  refine ⟨P, hP_monic, ?_⟩
  change Polynomial.aeval y P = 0
  have h1 : lGammaAlgEquivInf.toAlgHom (Polynomial.aeval (lGammaAlgEquivInf.symm y) P) =
      Polynomial.aeval y P := by
    rw [← Polynomial.aeval_algHom_apply lGammaAlgEquivInf.toAlgHom]
    exact congrArg (fun z => Polynomial.aeval z P) (lGammaAlgEquivInf.apply_symm_apply y)
  rw [← h1]
  change lGammaAlgEquivInf (Polynomial.eval₂ (algebraMap K LGamma) (lGammaAlgEquivInf.symm y) P) = 0
  rw [hP_ev, map_zero]

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalCurveLocBundle where
  kaehlerMap_injective_of_der := FptPurityGlobal.kaehlerMap_injective_of_der
  no_pole_of_der := FptPurityGlobal.no_pole_of_der
  isIntegral_K_of_derLInf_eq_zero := FptPurityGlobal.isIntegral_K_of_derLInf_eq_zero

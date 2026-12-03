-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:05:22.719001+00:00
-- url     : https://prove2.me/submissions/14f85a0a-732b-4031-9cc0-e276ec0d3792

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Theorems.hex_df.hex_46.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_dvr_lift

set_option autoImplicit false

noncomputable section

open scoped Polynomial
open FptNormContactSeed FptNormContactMap

namespace FptGlobalOneForm

section ExistsEtaProof

private lemma kaehlerMap_comp_apply {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
    (ω : KaehlerDifferential K A) :
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B ω) =
      KaehlerDifferential.map K K A C ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy])
    (fun a x _ hx => by
      rw [map_smul, ← algebraMap_smul B a, map_smul, map_smul, hx,
        ← algebraMap_smul C, ← algebraMap_smul C, ← IsScalarTower.algebraMap_apply A B C]
      simp only [algebraMap_smul]) hmem
  rintro _ ⟨a, rfl⟩
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply A B C]

private lemma kaehlerMap_toAlgHom_eq {K D L : Type} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    (ω : KaehlerDifferential K D) :
    HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K D L) ω = KaehlerDifferential.map K K D L ω := by
  have hmem : ω ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun a x _ hx => by
      rw [HodgeComputer.CechDeRham.kaehlerMap_smul, map_smul, hx, IsScalarTower.coe_toAlgHom', algebraMap_smul]) hmem
  rintro _ ⟨a, rfl⟩
  rw [HodgeComputer.CechDeRham.kaehlerMap_D, KaehlerDifferential.map_D]; rfl

private theorem not_maximal_bot_of_integral_over_poly {K O L : Type*} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O] [Algebra (Polynomial K) O]
    [IsScalarTower K (Polynomial K) O]
    [Field L] [Algebra (Polynomial K) L] [Algebra O L] [IsScalarTower (Polynomial K) O L]
    (ht_inj : Function.Injective (algebraMap (Polynomial K) L))
    (hO_int : ∀ x : O, IsIntegral (Polynomial K) x) :
    ¬ (⊥ : Ideal O).IsMaximal := by
  intro hmax
  let _ : Field (O ⧸ (⊥ : Ideal O)) := Ideal.Quotient.field (⊥ : Ideal O)
  let xO : O := algebraMap (Polynomial K) O Polynomial.X
  have hxO_ne : xO ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (ht_inj (by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
      change algebraMap O L xO = algebraMap (Polynomial K) L 0
      rw [h0, map_zero, map_zero]))
  have hmk_ne : Ideal.Quotient.mk (⊥ : Ideal O) xO ≠ 0 := fun h0 =>
    hxO_ne (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (⊥ : Ideal O) xO)⁻¹
  have hxu : xO * u = 1 := by
    have h1 : Ideal.Quotient.mk (⊥ : Ideal O) (xO * u - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hu, mul_inv_cancel₀ hmk_ne, sub_self]
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  obtain ⟨P, hPmon, hPu⟩ := hO_int u
  have hPu' : Polynomial.aeval u P = 0 := by rwa [Polynomial.aeval_def]
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon hd0
    rw [hP1, map_one] at hPu'
    exact one_ne_zero hPu'
  let Q : Polynomial K := 1 + ∑ i ∈ Finset.range d, P.coeff i * Polynomial.X ^ (d - i)
  have hQ0 : algebraMap (Polynomial K) L Q = 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
    have hO0 : algebraMap (Polynomial K) O Q = 0 := by
      have h1 : xO ^ d * Polynomial.aeval u P = 0 := by rw [hPu', mul_zero]
      rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ, hPmon.coeff_natDegree,
        map_add, map_sum, map_one, one_mul, map_pow, Polynomial.aeval_X, mul_add] at h1
      have hxd : xO ^ d * u ^ d = 1 := by rw [← mul_pow, hxu, one_pow]
      have hsum : xO ^ d * ∑ i ∈ Finset.range d, Polynomial.aeval u (Polynomial.C (P.coeff i) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range d, algebraMap (Polynomial K) O (P.coeff i * Polynomial.X ^ (d - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
        have hxi : xO ^ d * u ^ i = xO ^ (d - i) := by
          calc xO ^ d * u ^ i = xO ^ (d - i) * (xO ^ i * u ^ i) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hid]
            _ = xO ^ (d - i) := by rw [← mul_pow, hxu, one_pow, mul_one]
        calc xO ^ d * (algebraMap (Polynomial K) O (P.coeff i) * u ^ i)
            = algebraMap (Polynomial K) O (P.coeff i) * (xO ^ d * u ^ i) := by ring
          _ = algebraMap (Polynomial K) O (P.coeff i) * xO ^ (d - i) := by rw [hxi]
      rw [hxd, hsum] at h1
      simpa only [Q, map_add, map_one, map_sum, add_comm] using h1
    rw [hO0, map_zero]
  have hQeq0 : Q = 0 := ht_inj (hQ0.trans (map_zero _).symm)
  have hev0 := congrArg (Polynomial.evalRingHom (0 : K)) hQeq0
  simp only [Q, map_add, map_one, map_sum, map_mul, map_pow, map_zero, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at hev0
  have hsum0 : ∑ i ∈ Finset.range d, Polynomial.eval 0 (P.coeff i) * (0 : K) ^ (d - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hpos : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow hpos, mul_zero]
  rw [hsum0, add_zero] at hev0
  exact one_ne_zero hev0

private abbrev exists_dvr_lift_etaL :=
  @RegDvrLiftBundle.exists_dvr_lift_etaL HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_lift

theorem exists_etaO0 :
    ∃ η₀ : KaehlerDifferential K O0Ring, KaehlerDifferential.map K K O0Ring LGamma η₀ = etaL := by
  refine exists_mem_kaehler_of_local_regular (K := K) (O := O0Ring) (L := LGamma) etaL fun v hv_max => ?_
  have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := O0Ring) (L := LGamma)
    tParamL_transcendental (fun x => IsIntegral.of_finite (Polynomial K) x) (h0 ▸ hv_max)
  let Ov := Localization.AtPrime v
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O0Ring hv_ne Ov
  let : Algebra Ov LGamma := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap O0Ring LGamma)
    (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
  have : IsScalarTower O0Ring Ov LGamma := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsScalarTower K Ov LGamma := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K O0Ring LGamma, IsScalarTower.algebraMap_apply K O0Ring Ov,
      ← IsScalarTower.algebraMap_apply O0Ring Ov LGamma]
  have : IsFractionRing Ov LGamma := isFractionRing_atPrime v
  obtain ⟨ηv, hηv⟩ := exists_dvr_lift_etaL Ov (o0_dvr_kaehlerBasis v hv_ne)
  have : IsLocalizedModule v.primeCompl ((KaehlerDifferential.map K K O0Ring Ov).restrictScalars O0Ring) :=
    isLocalizedModule_kaehler (K := K) (A := O0Ring) (B := Ov) v.primeCompl
  obtain ⟨⟨ω, ⟨s, hs⟩⟩, hωs⟩ := IsLocalizedModule.surj v.primeCompl
    ((KaehlerDifferential.map K K O0Ring Ov).restrictScalars O0Ring) ηv
  refine ⟨s, hs, ω, ?_⟩
  have hcomp : KaehlerDifferential.map K K O0Ring LGamma ω =
      KaehlerDifferential.map K K Ov LGamma (KaehlerDifferential.map K K O0Ring Ov ω) :=
    (kaehlerMap_comp_apply (K := K) (A := O0Ring) (B := Ov) (C := LGamma) ω).symm
  rw [hcomp]
  change KaehlerDifferential.map K K Ov LGamma (((KaehlerDifferential.map K K O0Ring Ov).restrictScalars O0Ring) ω) = _
  rw [← hωs, Submonoid.smul_def, ← algebraMap_smul Ov s ηv, map_smul, hηv,
    ← algebraMap_smul LGamma (algebraMap O0Ring Ov s) etaL,
    ← IsScalarTower.algebraMap_apply O0Ring Ov LGamma]

/-- `η_L` lifts globally to a regular 1-form `η_∞ ∈ Ω¹_{O_∞/K}` via Dedekind gluing! -/
theorem exists_etaOInf :
    ∃ ηInf : KaehlerDifferential K OInfRing,
      KaehlerDifferential.map K K OInfRing LGammaInf ηInf =
        HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL := by
  let etaLInf : KaehlerDifferential K LGammaInf := HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL
  refine exists_mem_kaehler_of_local_regular (K := K) (O := OInfRing) (L := LGammaInf) etaLInf fun v hv_max => ?_
  have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := OInfRing) (L := LGammaInf)
    tParamL_inv_transcendental (fun x => IsIntegral.of_finite (Polynomial K) x) (h0 ▸ hv_max)
  let Ov := Localization.AtPrime v
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain OInfRing hv_ne Ov
  let : Algebra Ov LGammaInf := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap OInfRing LGammaInf)
    (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
  have : IsScalarTower OInfRing Ov LGammaInf := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsScalarTower K Ov LGammaInf := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K OInfRing LGammaInf, IsScalarTower.algebraMap_apply K OInfRing Ov,
      ← IsScalarTower.algebraMap_apply OInfRing Ov LGammaInf]
  have : IsFractionRing Ov LGammaInf := isFractionRing_atPrime v
  let : Algebra Ov LGamma := (lGammaAlgEquivInf.symm.toRingHom.comp (algebraMap Ov LGammaInf)).toAlgebra
  have : IsScalarTower K Ov LGamma := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K LGamma c = lGammaAlgEquivInf.symm (algebraMap Ov LGammaInf (algebraMap K Ov c))
    rw [← IsScalarTower.algebraMap_apply K Ov LGammaInf, lGammaAlgEquivInf.symm.commutes]
  have : IsFractionRing Ov LGamma := by
    refine
      { map_units := fun s => (IsLocalization.map_units LGammaInf s).map lGammaAlgEquivInf.symm.toRingHom
        surj := fun z => by
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Ov) (lGammaAlgEquivInf z)
          refine ⟨⟨a, b⟩, ?_⟩
          have h1 := congrArg lGammaAlgEquivInf.symm hab
          simp only [map_mul, AlgEquiv.symm_apply_apply] at h1
          exact h1
        exists_of_eq := fun {x y} hxy =>
          IsLocalization.exists_of_eq (M := nonZeroDivisors Ov) (S := LGammaInf)
            (lGammaAlgEquivInf.symm.injective hxy) }
  obtain ⟨ηv, hηv⟩ := exists_dvr_lift_etaL Ov (oInf_dvr_kaehlerBasis v hv_ne)
  have hηv_Inf : KaehlerDifferential.map K K Ov LGammaInf ηv = etaLInf := by
    have hcomp : HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom (KaehlerDifferential.map K K Ov LGamma ηv) =
        KaehlerDifferential.map K K Ov LGammaInf ηv := by
      rw [← kaehlerMap_toAlgHom_eq, ← kaehlerMap_toAlgHom_eq, ← LinearMap.comp_apply,
        ← HodgeComputer.CechDeRham.kaehlerMap_comp]
      exact congrArg (fun φ => HodgeComputer.CechDeRham.kaehlerMap φ ηv)
        (AlgHom.ext fun x => lGammaAlgEquivInf.apply_symm_apply _)
    rw [← hcomp, hηv]
  have : IsLocalizedModule v.primeCompl ((KaehlerDifferential.map K K OInfRing Ov).restrictScalars OInfRing) :=
    isLocalizedModule_kaehler (K := K) (A := OInfRing) (B := Ov) v.primeCompl
  obtain ⟨⟨ω, ⟨s, hs⟩⟩, hωs⟩ := IsLocalizedModule.surj v.primeCompl
    ((KaehlerDifferential.map K K OInfRing Ov).restrictScalars OInfRing) ηv
  refine ⟨s, hs, ω, ?_⟩
  have hcomp : KaehlerDifferential.map K K OInfRing LGammaInf ω =
      KaehlerDifferential.map K K Ov LGammaInf (KaehlerDifferential.map K K OInfRing Ov ω) :=
    (kaehlerMap_comp_apply (K := K) (A := OInfRing) (B := Ov) (C := LGammaInf) ω).symm
  rw [hcomp]
  change KaehlerDifferential.map K K Ov LGammaInf (((KaehlerDifferential.map K K OInfRing Ov).restrictScalars OInfRing) ω) = _
  rw [← hωs, Submonoid.smul_def, ← algebraMap_smul Ov s ηv, map_smul, hηv_Inf,
    ← algebraMap_smul LGammaInf (algebraMap OInfRing Ov s) etaLInf,
    ← IsScalarTower.algebraMap_apply OInfRing Ov LGammaInf]

end ExistsEtaProof

end FptGlobalOneForm

open FptNormContactSeed FptNormContactMap FptGlobalOneForm

theorem solution :
    (∃ η₀ : KaehlerDifferential K O0Ring, KaehlerDifferential.map K K O0Ring LGamma η₀ = etaL) ∧
    (∃ ηInf : KaehlerDifferential K OInfRing,
      KaehlerDifferential.map K K OInfRing LGammaInf ηInf =
        HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL) :=
  ⟨FptGlobalOneForm.exists_etaO0, FptGlobalOneForm.exists_etaOInf⟩

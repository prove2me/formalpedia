-- Prove2me | solution 1 for GlobalTheory.T.eichlerShimura_kummer_function_uniform_exceptional_primes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:26.175746+00:00
-- url     : https://prove2.me/submissions/e4d54be5-35d1-4a05-8305-879aba8daec2

import Mathlib
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerFunctionUniformExceptionalPr
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerFunctionUniformExceptionalPrStatement
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Theorems.hex_86.hex_13.Thm_GlobalTheory_InertiaMovesRoot_exists_cong_of_cong_on_fixed
import Theorems.hex_2f.hex_91.Thm_GlobalTheory_InertiaRestrict_mem_inertia_of_sub_lt_one
import Theorems.hex_e3.hex_c8.Thm_GlobalTheory_KZ_Betti_toGQ_sl
import Theorems.hex_3b.hex_cc.Thm_GlobalTheory_KZ_ES_Exact_exists_ext
import Theorems.hex_85.hex_5b.Thm_GlobalTheory_KZ_ES_Exact_fix_root
import Theorems.hex_58.hex_17.Thm_GlobalTheory_KZ_ES_Exact_gauss_map
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_KZ_ES_Exact_lev_mono
import Theorems.hex_ec.hex_bb.Thm_GlobalTheory_KZ_ES_Exact_lt_one_iff
import Theorems.hex_b5.hex_de.Thm_GlobalTheory_KZ_ES_Exact_mem_levF
import Theorems.hex_03.hex_20.Thm_GlobalTheory_KZ_ES_Exact_mem_of_fixed
import Theorems.hex_b6.hex_e8.Thm_GlobalTheory_KZ_ES_Exact_normal_levF
import Theorems.hex_b3.hex_54.Thm_GlobalTheory_KZ_ES_Exact_not_lt_of_coprime
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_KZ_ES_Exact_rootF_le
import Theorems.hex_32.hex_20.Thm_GlobalTheory_KZ_ES_Ues_const_mem_un
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_KZ_ES_Ues_lev_const
import Theorems.hex_4a.hex_d9.Thm_GlobalTheory_KZ_ES_Ues_lev_div
import Theorems.hex_db.hex_56.Thm_GlobalTheory_KZ_ES_Ues_lev_gal
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_KZ_ES_Ues_lev_mul
import Theorems.hex_74.hex_37.Thm_GlobalTheory_KZ_ES_Ues_lev_pow
import Theorems.hex_da.hex_b7.Thm_GlobalTheory_KZ_ES_Ues_lev_sl
import Theorems.hex_a7.hex_97.Thm_GlobalTheory_KZ_ES_Ues_toGQ_mul
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_KZ_ES_Ues_val_mul_sub_one
import Theorems.hex_d9.hex_52.Thm_GlobalTheory_KZ_ES_exists_dom_gauss
import Theorems.hex_3a.hex_8e.Thm_GlobalTheory_KZ_ES_lev_heckeProd
import Theorems.hex_25.hex_89.Thm_GlobalTheory_KZ_ES_lev_jK
import Theorems.hex_8d.hex_a3.Thm_GlobalTheory_KZ_KmapA_un_map
import Theorems.hex_79.hex_59.Thm_GlobalTheory_KZ_Tower_overY_comap_sl_gal
import Theorems.hex_98.hex_01.Thm_GlobalTheory_KZ_UnClosure_un_closure
import Theorems.hex_f1.hex_c0.Thm_GlobalTheory_KZ_UnRoot_exists_comap_eq
import Theorems.hex_f6.hex_47.Thm_GlobalTheory_KZ_UnRoot_fix_adjoin
import Theorems.hex_d0.hex_e4.Thm_GlobalTheory_KZ_UnRoot_fix_root
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_KZ_UnRoot_val_comap_eq_one
import Theorems.hex_d8.hex_5e.Thm_GlobalTheory_KZ_UnRoot_val_eq_one_iff
import Theorems.hex_1a.hex_a3.Thm_GlobalTheory_KumVal_cong_on_adjoin
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_ProlongConj_mem_of_isIntegral
import Theorems.hex_52.hex_d9.Thm_GlobalTheory_Published_AbVarRed_mem_inertia_iff
import Theorems.hex_9c.hex_5f.Thm_GlobalTheory_T_gaussValuation_unique_on_lthRoot_level_fields
import Theorems.hex_19.hex_35.Thm_GlobalTheory_T_kronecker_congruence_modularFunctionTower_level
import Theorems.hex_fa.hex_b2.Thm_GlobalTheory_T_mem_valuationSubring_galois_iff_of_kummer_stable
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_T_overAffineJLine_comap_sl_gal
import Theorems.hex_42.hex_74.Thm_GlobalTheory_T_rootF_finiteDimensional_isGalois_isPGroup
import Theorems.hex_77.hex_b6.Thm_GlobalTheory_TameKummer_minpoly_eq
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_inert_fixes_root_of_unit_ratio
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_inert_moves_root (W K F : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K] [CharZero K]
    [Algebra W K] [IsFractionRing W K] [Field F] [Algebra K F] [IsAlgClosure K F] [Algebra W F] [IsScalarTower W K F]
    (O : ValuationSubring F) (h1 : ∀ w : W, algebraMap W F w ∈ O)
    (h2 : ∀ w ∈ IsLocalRing.maximalIdeal W, algebraMap W F w ∈ O.nonunits) (ϖ : W) (hϖ : Irreducible ϖ) (l : ℕ)
    (hl : l ≠ 0) (ζ π : F) (hζ : IsPrimitiveRoot ζ l) (hπ : π ^ l = algebraMap W F ϖ) :
    ∃ (σ : F ≃ₐ[K] F) (ξ : F), Inert O σ ∧ IsPrimitiveRoot ξ l ∧ σ π = ξ * π := by
  have hπ' : π ^ l = algebraMap K F (algebraMap W K ϖ) := by rw [hπ, ← IsScalarTower.algebraMap_apply]
  have hmin := GlobalTheory.TameKummer.minpoly_eq K hϖ hl (ρ := π) hπ'
  have hmin' := GlobalTheory.TameKummer.minpoly_eq K hϖ hl (ρ := ζ * π)
    (by rw [mul_pow, hζ.pow_eq_one, _root_.one_mul]; exact hπ')
  haveI : IsGalois K F := {}
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) F (x := ζ * π) (y := π)).1
    (hmin'.trans hmin.symm)
  change g π = ζ * π at hg
  let S := integralClosure W F
  have hc : SMulCommClass (F ≃ₐ[K] F) W F := ⟨fun g v x => by
    rw [← IsScalarTower.algebraMap_smul K v x, ← IsScalarTower.algebraMap_smul K v (g • x)]
    simp only [AlgEquiv.smul_def, Algebra.smul_def, _root_.map_mul, AlgEquiv.commutes]⟩
  letI : TopologicalSpace S := ⊥
  haveI : DiscreteTopology S := ⟨rfl⟩
  haveI : ContinuousSMul (F ≃ₐ[K] F) S := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := K) (x : F)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let H := MulAction.stabilizer (F ≃ₐ[K] F) π
  have hH : IsClosed (H : Set (F ≃ₐ[K] F)) :=
    H.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral (K := K) π)
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hSO : ∀ b : F, IsIntegral W b → b ∈ O := fun b hb => GlobalTheory.ProlongConj.mem_of_isIntegral O h1 hb
  let incl : S →+* O := (S.val.toRingHom).codRestrict O (fun b => hSO b b.2)
  let Q : Ideal S := (IsLocalRing.maximalIdeal O).comap incl
  have hQ : ∀ b : S, b ∈ Q ↔ O.valuation (b : F) < 1 := fun b =>
    ValuationSubring.valuation_lt_one_iff O (incl b)
  obtain ⟨a₁, ha₁, a₂, ha₂, hcong⟩ := GlobalTheory.InertiaMovesRoot.exists_cong_of_cong_on_fixed (R := W) H Q g
    (fun b hb => by
      rw [hQ]
      refine cong_on_adjoin W K F O h1 h2 ϖ hϖ l hl π hπ g b ?_ ((O.valuation_le_one_iff _).mpr (hSO b b.2))
      rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K {π}),
        IntermediateField.mem_fixedField_iff]
      intro e he
      exact congrArg Subtype.val (hb e (he ⟨π, IntermediateField.mem_adjoin_simple_self K π⟩)))
  let σ := a₂ * g * a₁
  have hσπ : σ π = a₂ ζ * π := by
    have e1 : a₁ π = π := ha₁
    have e2 : a₂ π = π := ha₂
    simp only [σ, AlgEquiv.mul_apply, e1, hg, map_mul, e2]
  have hσS : ∀ b : F, IsIntegral W b → O.valuation (σ b - b) < 1 := fun b hb =>
    (hQ (σ • ⟨b, hb⟩ - ⟨b, hb⟩)).1 (hcong ⟨b, hb⟩)
  have hin := GlobalTheory.InertiaRestrict.mem_inertia_of_sub_lt_one W K F O h1 σ hσS
  rw [GlobalTheory.Published.AbVarRed.mem_inertia_iff] at hin
  exact ⟨σ, a₂ ζ, fun x hx => hin.2 x ((O.valuation_le_one_iff x).1 hx), hζ.map_of_injective a₂.injective, hσπ⟩
end GlobalTheory.KumVal
end
section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_inert_fixes (W K Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K]
    [CharZero K] [Algebra W K] [IsFractionRing W K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (B : ValuationSubring Ω) (h1 : ∀ x : W, algebraMap K Ω (algebraMap W K x) ∈ B)
    (h2 : ∀ x ∈ IsLocalRing.maximalIdeal W, algebraMap K Ω (algebraMap W K x) ∈ B.nonunits)
    (N : ℕ) (hN : 0 < N) (hvN : B.valuation (N : Ω) = 1) (ζ : Ω) (hζ : IsPrimitiveRoot ζ N)
    (w : K) (θ : Ω) (hw : w ≠ 0) (hθ : θ ^ N = algebraMap K Ω w)
    (hfix : ∀ g : Ω ≃ₐ[K] Ω, Inert B g → g θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  letI : Algebra W Ω := ((algebraMap K Ω).comp (algebraMap W K)).toAlgebra
  haveI : IsScalarTower W K Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap W Ω ϖ) hN
  obtain ⟨σ, ξ, hσ, hξ, hσπ⟩ := exists_inert_moves_root W K Ω B h1 h2 ϖ hϖ N hN.ne' ζ π hζ hπ
  obtain ⟨m, u, hwu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := K) hϖ hw
  have hϖK : algebraMap W K ϖ ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective W K)]; exact hϖ.ne_zero
  have hπ' : π ^ N = algebraMap K Ω (algebraMap W K ϖ) := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hπ'
    exact hϖK ((_root_.map_eq_zero _).1 hπ')
  have hu1 : B.valuation (algebraMap K Ω (algebraMap W K (u : W))) = 1 :=
    ValuationSubring.valuation_unit B (Units.map (((algebraMap W Ω).codRestrict B h1).toMonoidHom) u)
  rw [Units.smul_def, Algebra.smul_def] at hwu
  have hpow : (θ / π ^ m) ^ N = algebraMap K Ω (algebraMap W K (u : W)) := by
    rw [div_pow, hθ, hwu, map_mul, map_zpow₀, ← hπ', ← zpow_natCast (π ^ m), ← zpow_natCast π, ← zpow_mul,
      ← zpow_mul, mul_comm m, mul_div_cancel_right₀ _ (zpow_ne_zero _ hπ0)]
  have hq : σ (θ / π ^ m) = θ / π ^ m := by
    refine GlobalTheory.inert_fixes_root_of_unit_ratio K Ω B σ N 1 _ hN hvN hσ (map_one σ) one_ne_zero ?_ ?_
    · rw [hpow]; exact σ.commutes _
    · rw [one_pow, div_one, hpow, hu1]
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hθ
    exact hw ((_root_.map_eq_zero _).1 hθ)
  have hξm : ξ ^ m = 1 := by
    rw [map_div₀, hfix σ hσ, map_zpow₀, hσπ, mul_zpow, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hθ0, inv_inj] at hq
    exact (mul_eq_right₀ (zpow_ne_zero _ hπ0)).1 hq
  obtain ⟨q, hq⟩ := (hξ.zpow_eq_one_iff_dvd m).1 hξm
  refine ⟨algebraMap W K ϖ ^ q, zpow_ne_zero _ hϖK, ?_⟩
  rw [hwu, hq, ← zpow_natCast (algebraMap W K ϖ ^ q), ← zpow_mul, mul_comm q,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ hϖK), hu1]
end GlobalTheory.KumVal
end
section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_inert_fixes_dedekind (A K Ω : Type) [CommRing A] [IsDedekindDomain A] [Field K]
    [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (B : ValuationSubring Ω) (hB : ∀ x : A, algebraMap K Ω (algebraMap A K x) ∈ B)
    (N : ℕ) (hN : 0 < N) (hvN : B.valuation (N : Ω) = 1) (ζ : Ω) (hζ : IsPrimitiveRoot ζ N)
    (w : K) (θ : Ω) (hw : w ≠ 0) (hθ : θ ^ N = algebraMap K Ω w)
    (hfix : ∀ g : Ω ≃ₐ[K] Ω, Inert B g → g θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  let f : A →+* B := ((algebraMap K Ω).comp (algebraMap A K)).codRestrict B hB
  let P : Ideal A := (IsLocalRing.maximalIdeal B).comap f
  have hP : ∀ a : A, a ∈ P ↔ B.valuation (algebraMap K Ω (algebraMap A K a)) < 1 := fun a =>
    B.valuation_lt_one_iff (f a)
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hone : ∀ a : A, a ∉ P → B.valuation (algebraMap K Ω (algebraMap A K a)) = 1 := fun a ha =>
    le_antisymm ((B.valuation_le_one_iff _).2 (hB a)) (not_lt.1 fun h => ha ((hP a).2 h))
  by_cases hP0 : P = ⊥
  · refine ⟨1, one_ne_zero, ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) w
    have ha0 : a ≠ 0 := by rintro rfl; simp at hw
    rw [one_pow, div_one, map_div₀, map_div₀, hone a (by rw [hP0]; simpa using ha0),
      hone b (by rw [hP0]; simpa using nonZeroDivisors.ne_zero hb), div_one]
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨P, inferInstance, hP0⟩
  let W := v.valuationSubringAtPrime K
  haveI : IsLocalization P.primeCompl W :=
    Localization.subalgebra.isLocalization_ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  haveI : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP0 W
  have key : ∀ (a : A) (s : P.primeCompl), B.valuation (algebraMap K Ω (algebraMap W K (IsLocalization.mk' W a s))) =
      B.valuation (algebraMap K Ω (algebraMap A K a)) := fun a s => by
    have e := congrArg (fun y => B.valuation (algebraMap K Ω (algebraMap W K y))) (IsLocalization.mk'_spec W a s)
    simp only [map_mul, ← IsScalarTower.algebraMap_apply A W K] at e
    rwa [hone s s.2, _root_.mul_one] at e
  refine exists_unit_of_inert_fixes W K Ω B (fun x => ?_) (fun x hx => ?_) N hN hvN ζ hζ w θ hw hθ hfix
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [← B.valuation_le_one_iff, key, B.valuation_le_one_iff]
    exact hB a
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [ValuationSubring.mem_nonunits_iff, key, ← hP]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff W P a s).1 hx
end GlobalTheory.KumVal
end
section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_kum_eq_zero : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N →
    ∀ (w : K) (θ : Ω), w ≠ 0 → θ ^ N = algebraMap K Ω w →
    ∀ B : ValuationSubring Ω, GlobalTheory.NeedB.Over (FunctionField.ringOfIntegers k K).toSubring B →
      (∀ g : Ω ≃ₐ[K] Ω, Inert B g → kum (N := N) ζ θ g = 0) →
      ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ N ζ hN hζ w θ hw hθ B hB hk
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : CharZero K := (((algebraMap k[X] K).comp Polynomial.C).charZero_iff (RingHom.injective _)).1 inferInstance
  haveI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have hNK0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hNinv : (N : K)⁻¹ ∈ FunctionField.ringOfIntegers k K := by
    have : ((algebraMap k[X] K).comp Polynomial.C) ((N : k)⁻¹) = (N : K)⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [← this]
    exact Subalgebra.algebraMap_mem _ _
  have hvN : B.valuation (N : Ω) = 1 := by
    have h1 : B.valuation (N : Ω) ≤ 1 := (B.valuation_le_one_iff _).2 (natCast_mem B N)
    have h2 := (B.valuation_le_one_iff _).2 (hB _ hNinv)
    have h0 : (N : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]; exact (_root_.map_ne_zero _).2 hNK0
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at h2
    exact le_antisymm h1 h2
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hθ
    exact hw ((_root_.map_eq_zero _).1 hθ)
  refine exists_unit_of_inert_fixes_dedekind (FunctionField.ringOfIntegers k K) K Ω B (fun x => hB _ x.2) N hN hvN ζ hζ
    w θ hw hθ fun g hg => ?_
  have hξ : (g θ / θ) ^ N = 1 := by
    rw [div_pow, ← map_pow, hθ, g.commutes, div_self ((_root_.map_ne_zero _).2 hw)]
  obtain ⟨i, hiN, hi⟩ := hζ.eq_pow_of_pow_eq_one hξ
  have h1 : g θ = ζ ^ ((i : ZMod N)).val * θ := by
    rw [ZMod.val_cast_of_lt hiN, hi]; field_simp
  have h2 := kum_choose_spec (N := N) ⟨_, h1⟩
  rwa [hk g hg, ZMod.val_zero, pow_zero, _root_.one_mul] at h2
end GlobalTheory.KumVal
end
section
open scoped MatrixGroups TensorProduct
open Polynomial
namespace GlobalTheory.KZ.UnRoot
theorem core {k K L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (B : ValuationSubring L) (hB : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) ∈ B) {l : ℕ} (hl : 0 < l)
    (f : K) (hf : f ≠ 0) (θ : L) (hθ : θ ^ l = algebraMap K L f) (T : Finset K)
    (hT : ∀ φ : L →+* L, (∀ x, B.valuation x ≤ 1 → B.valuation (φ x - x) < 1) →
      (∀ t ∈ T, φ (algebraMap K L t) = algebraMap K L t) → φ θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K L (f / c ^ l)) = 1 := by
  classical
  let E : IntermediateField (RatFunc k) K := IntermediateField.adjoin (RatFunc k) ((insert f T : Finset K) : Set K)
  have hE : ∀ t ∈ insert f T, t ∈ E := fun t ht => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 ht)
  haveI : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsAlgebraic E K := inferInstance
  haveI : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure E L := ⟨inferInstance, Algebra.IsAlgebraic.trans E K L⟩
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap (RatFunc k) K).injective
  haveI : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  haveI : NeZero (l : L) := ⟨Nat.cast_ne_zero.2 hl.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L l
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hθ
    exact hf ((map_eq_zero _).1 hθ.symm)
  obtain ⟨c, hc, hv⟩ := GlobalTheory.KumVal.exists_unit_of_kum_eq_zero k E L l ζ hl hζ ⟨f, hE f (Finset.mem_insert_self _ _)⟩ θ
    (fun h => hf (congrArg Subtype.val h)) hθ B (by
      intro x hx
      have hx' : IsIntegral k[X] x := hx
      obtain ⟨p, hp, hpx⟩ := hx'
      let ρ : k[X] →+* B := ((algebraMap K L).comp (algebraMap k[X] K)).codRestrict B hB
      have hi : IsIntegral B (algebraMap E L x) := by
        refine ⟨p.map ρ, hp.map ρ, ?_⟩
        rw [eval₂_map]
        have := congrArg (algebraMap E L) hpx
        rw [hom_eval₂, map_zero] at this
        exact this
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
      rw [← hy]; exact y.2)
    (fun g hg => GlobalTheory.NeedB.kum_eq_of hζ hθ0 0 (by
      have := hT (g : L →+* L) hg fun t ht => g.commutes ⟨t, hE t (Finset.mem_insert_of_mem ht)⟩
      simpa using this))
  refine ⟨c, fun h => hc (Subtype.ext h), ?_⟩
  exact hv
end GlobalTheory.KZ.UnRoot
end
section
open scoped MatrixGroups TensorProduct
open Polynomial
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
namespace GlobalTheory.KZ.UnRoot
theorem mem_Un_of_root_mem_adjoin : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (m l : ℕ), 0 < m → 0 < l → ∀ (θ : AlgebraicClosure X.K) (f : X.Kˣ), θ ∈ IntermediateField.adjoin X.K {y : AlgebraicClosure X.K | ∃ U ∈ X.Un m, y ^ m = algebraMap X.K (AlgebraicClosure X.K) (U : X.K)} → θ ^ l = algebraMap X.K (AlgebraicClosure X.K) (f : X.K) → f ∈ X.Un l := by
  intro Ω _ _ _ ε X m l hm hl θ f hθ hf W hW
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℚ Ω).injective
  obtain ⟨B, rfl⟩ := exists_comap_eq (algebraMap X.K (AlgebraicClosure X.K)) W
  let e := RatFunc.algEquivOfTranscendental X.jK (GlobalTheory.K4.jK_transcendental X)
  let ψ : RatFunc Ω →ₐ[Ω] X.K := (IntermediateField.val _).comp e.toAlgHom
  letI : Algebra (RatFunc Ω) X.K := ψ.toRingHom.toAlgebra
  letI : Algebra (Polynomial Ω) X.K := (ψ.toRingHom.comp (algebraMap (Polynomial Ω) (RatFunc Ω))).toAlgebra
  haveI : IsScalarTower (Polynomial Ω) (RatFunc Ω) X.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic (RatFunc Ω) X.K := ⟨fun x => by
    refine (X.alg_j x).ringHom_of_comp_eq (e.symm : _ →+* RatFunc Ω) (RingHom.id _) e.symm.injective ?_
    ext a
    show ((e (e.symm a) : _) : X.K) = a
    rw [e.apply_symm_apply]⟩
  have hp : ∀ p : (Polynomial Ω), algebraMap (Polynomial Ω) X.K p ∈ B.comap (algebraMap X.K (AlgebraicClosure X.K)) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have : algebraMap (Polynomial Ω) X.K (C a) = algebraMap Ω X.K a := by
        rw [← ψ.commutes a]; rfl
      rw [this]; exact hW.1 a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a h =>
      have : algebraMap (Polynomial Ω) X.K Polynomial.X = X.jK := by
        show ((e (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) : _) : X.K) = _
        rw [RatFunc.algebraMap_X, RatFunc.algEquivOfTranscendental_X]
      rw [pow_succ, ← mul_assoc, map_mul, this]
      exact mul_mem h hW.2
  have hmB : B.valuation (m : AlgebraicClosure X.K) = 1 := by
    have h1 : (B.comap (algebraMap X.K (AlgebraicClosure X.K))).valuation (algebraMap Ω X.K (m : Ω)) = 1 := by
      rw [val_eq_one_iff, ← map_inv₀]
      exact ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hm.ne'), hW.1 _, hW.1 _⟩
    rw [val_comap_eq_one] at h1
    simpa using h1
  obtain ⟨T, hT⟩ := fix_adjoin (fun φ => ∀ x, B.valuation x ≤ 1 → B.valuation (φ x - x) < 1) _ (by
    rintro y ⟨U, hU, hy⟩
    obtain ⟨g, hg⟩ := hU _ hW
    rw [val_comap_eq_one, map_div₀, map_pow] at hg
    exact ⟨{(U : X.K), (g : X.K)}, fun φ hq h => fix_root B hm.ne' hmB hy ((_root_.map_ne_zero _).2 g.ne_zero) hg φ
      (h _ (by simp)) (h _ (by simp)) hq⟩) hθ
  obtain ⟨c, hc, hv⟩ := core (k := Ω) B hp hl (f : X.K) f.ne_zero θ hf T hT
  exact ⟨Units.mk0 c hc, (val_comap_eq_one _ _ _).2 hv⟩
end GlobalTheory.KZ.UnRoot
end
section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_modularUnits_of_root_mem_kummer_adjoin : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (m l : ℕ), 0 < m → 0 < l → ∀ (θ : AlgebraicClosure X.K) (f : X.Kˣ), θ ∈ IntermediateField.adjoin X.K {y : AlgebraicClosure X.K | ∃ U ∈ X.Un m, y ^ m = algebraMap X.K (AlgebraicClosure X.K) (U : X.K)} → θ ^ l = algebraMap X.K (AlgebraicClosure X.K) (f : X.K) → f ∈ X.Un l := by
  first | exact @GlobalTheory.KZ.UnRoot.mem_Un_of_root_mem_adjoin | exact GlobalTheory.KZ.UnRoot.mem_Un_of_root_mem_adjoin | (intros; apply GlobalTheory.KZ.UnRoot.mem_Un_of_root_mem_adjoin <;> assumption)
end
section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory.KZ.ES.Exact
theorem GlobalTheory.KZ.ES.pow_of_gauss_congr_one : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring Ω, ((q : ℕ) : Ω) ∈ V.nonunits → ∀ W : ValuationSubring X.K, Gauss X.jK V W → ∀ (n k : ℕ) (U : X.Kˣ), U ∈ X.Un (l ^ n) → Lev X (M₀ * l ^ k) U → W.valuation ((U : X.K) - 1) < 1 → ∃ g : X.Kˣ, U = g ^ (l ^ n) := by
  intro Ω _ _ _ ε X hhol l M₀ hl hM₀ hlM
  obtain ⟨S, hS⟩ := GlobalTheory.T.gaussValuation_unique_on_lthRoot_level_fields ε X hhol l M₀ hl hM₀
  refine ⟨insert l S, fun q hq hqS V hqV W hW n k U hU hlev hU1 => ?_⟩
  rw [Finset.mem_insert, not_or] at hqS
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := algebraRat.charZero Ω
  have hroot : ∀ m : ℕ, 0 < m → ∃ ζ : levF X M₀, IsPrimitiveRoot ζ m := fun m hm => by
    haveI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
    exact ⟨_, hζ.map_of_injective (algebraMap Ω (levF X M₀)).injective⟩
  have hm : 0 < l ^ n := pow_pos hl.pos n
  obtain ⟨W', hW'⟩ := exists_ext (algebraMap X.K (AlgebraicClosure X.K)) W
  have hG : Gauss (algebraMap X.K (AlgebraicClosure X.K) X.jK) V W' :=
    (gauss_map (IsScalarTower.toAlgHom Ω X.K (AlgebraicClosure X.K)) hW' X.jK V).2 hW
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.rootF_finiteDimensional_isGalois_isPGroup ε X l M₀ k n hl hM₀ hlM U hlev
  set L := rootF X M₀ (M₀ * l ^ k) (l ^ n) U with hL
  let WL : ValuationSubring L := W'.comap (algebraMap L (AlgebraicClosure X.K))
  have hWL : ∀ x : L, algebraMap L (AlgebraicClosure X.K) x ∈ W' ↔ x ∈ WL := fun x => Iff.rfl
  haveI := normal_levF X M₀
  have hstab : ∀ (τ : L ≃ₐ[levF X M₀] L) (x : L), τ x ∈ WL ↔ x ∈ WL := by
    refine GlobalTheory.T.mem_valuationSubring_galois_iff_of_kummer_stable l hl (levF X M₀) L h3 (hroot l hl.pos) WL ?_
    rintro θ hθ ⟨a, ha⟩ τ x hx
    obtain ⟨f, hf, hfa⟩ := (mem_levF X M₀ _).1 a.2
    have hθf : (θ : AlgebraicClosure X.K) ^ l = algebraMap X.K (AlgebraicClosure X.K) f := by
      rw [hfa]; exact (congrArg Subtype.val ha).symm
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [map_zero] at hθf
      exact hθ (Subtype.ext (pow_eq_zero_iff hl.ne_zero |>.1 hθf))
    have hfU : Units.mk0 f hf0 ∈ X.Un l := GlobalTheory.T.mem_modularUnits_of_root_mem_kummer_adjoin ε X (l ^ n) l hm hl.pos θ _
      (rootF_le X (fun g W hW => (GlobalTheory.T.overAffineJLine_comap_sl_gal ε X ε.injective hhol W hW).1 g) _ _ _ U hU θ θ.2) hθf
    let τ' := τ.liftNormal (AlgebraicClosure X.K)
    let σ : AlgebraicClosure X.K →ₐ[Ω] AlgebraicClosure X.K := (τ'.restrictScalars Ω : _ ≃ₐ[Ω] _)
    have hj : σ (algebraMap X.K (AlgebraicClosure X.K) X.jK) = algebraMap X.K (AlgebraicClosure X.K) X.jK :=
      τ'.commutes ⟨_, (mem_levF X M₀ _).2 ⟨_, lev_jK X M₀, rfl⟩⟩
    have hG2 : Gauss (algebraMap X.K (AlgebraicClosure X.K) X.jK) V (W'.comap σ.toRingHom) := by
      refine (gauss_map σ (W := W'.comap σ.toRingHom) (W' := W') (fun _ => ValuationSubring.mem_comap.symm) _ V).1 ?_
      rw [hj]; exact hG
    have hx' : (x : AlgebraicClosure X.K) ∈ IntermediateField.adjoin (levF X M₀) {(θ : AlgebraicClosure X.K)} := by
      have : L.val x ∈ (IntermediateField.adjoin (levF X M₀) {θ}).map L.val := ⟨x, hx, rfl⟩
      rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
    have key := hS q hq hqS.2 V hqV _ _ hG2 hG θ _ hfU hf hθf x hx'
    rw [ValuationSubring.mem_comap] at key
    rw [← hWL, ← hWL, ← τ.liftNormal_commutes]
    exact key
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap X.K (AlgebraicClosure X.K) U) hm
  have hyL : y ∈ L := IntermediateField.subset_adjoin _ _
    (Or.inr ⟨1, one_mem _, by rw [map_one, X.sl_one]; exact hy⟩)
  obtain ⟨ζ, hζ⟩ := hroot _ hm
  have hqW : W'.valuation (q : AlgebraicClosure X.K) < 1 := by
    have := (lt_one_iff (algebraMap Ω (AlgebraicClosure X.K)) hG.1 q).2 (V.mem_nonunits_iff.1 hqV)
    rwa [map_natCast] at this
  have hqL : WL.valuation (q : L) < 1 := by
    rw [← lt_one_iff _ hWL, map_natCast]; exact hqW
  have hv : ¬ WL.valuation ((l ^ n : ℕ) : L) < 1 :=
    not_lt_of_coprime WL (Nat.Coprime.pow_left n ((Nat.coprime_primes hl hq).2 (Ne.symm hqS.1))) hqL
  have hy1 : WL.valuation ((⟨y, hyL⟩ : L) ^ (l ^ n) - 1) < 1 := by
    rw [← lt_one_iff _ hWL, map_sub, map_pow, map_one]
    have := (lt_one_iff _ hW' _).2 hU1
    rw [map_sub, map_one, ← hy] at this
    exact this
  have hyT : y ∈ (levF X (M₀ * l ^ k)).toSubfield := by
    refine mem_of_fixed L _ (fun a => ?_) ⟨y, hyL⟩ fun τ hτ => ?_
    · obtain ⟨f, hf, hfa⟩ := (mem_levF X M₀ _).1 a.2
      exact (mem_levF X _ _).2 ⟨f, lev_mono X (Dvd.intro _ rfl) hf, hfa⟩
    · refine fix_root WL τ (hstab τ) hm hζ hv hy1 (hτ _ ?_)
      exact (mem_levF X _ _).2 ⟨U, hlev, hy.symm⟩
  obtain ⟨g, -, hg⟩ := (mem_levF X _ _).1 hyT
  have hgU : g ^ (l ^ n) = U := (algebraMap X.K (AlgebraicClosure X.K)).injective (by rw [map_pow, hg, hy])
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hgU
    exact U.ne_zero hgU.symm
  exact ⟨Units.mk0 g hg0, Units.ext (by simp [hgU])⟩
end
section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.isPow_of_gauss_valuation_congr_one_almost_all_primes : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring Ω, ((q : ℕ) : Ω) ∈ V.nonunits → ∀ W : ValuationSubring X.K, Gauss X.jK V W → ∀ (n k : ℕ) (U : X.Kˣ), U ∈ X.Un (l ^ n) → Lev X (M₀ * l ^ k) U → W.valuation ((U : X.K) - 1) < 1 → ∃ g : X.Kˣ, U = g ^ (l ^ n) := by
  first | exact @GlobalTheory.KZ.ES.pow_of_gauss_congr_one | exact GlobalTheory.KZ.ES.pow_of_gauss_congr_one | (intros; apply GlobalTheory.KZ.ES.pow_of_gauss_congr_one <;> assumption)
end
section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory.KZ.ES.Ues
theorem GlobalTheory.KZ.ES.eichlerShimura_unit : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s → ∀ (n k : ℕ) (f : X.Kˣ), f ∈ X.Un (l ^ n) → Lev X (M₀ * l ^ k) f → ∀ γ : SL(2, ℤ), DiagMod (M₀ * l ^ k) q γ → ∃ g : X.Kˣ, Nq X (M₀ * l ^ k) q f * X.sl (toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) = X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL γ) (f : X.K))) ^ q * (g : X.K) ^ (l ^ n) := by
  intro Ω _ _ _ ε X hhol l M₀ hl hM₀ hlM
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨S₁, hS₁⟩ := GlobalTheory.T.kronecker_congruence_modularFunctionTower_level ε X hhol l M₀ hl hM₀
  obtain ⟨S₂, hS₂⟩ := GlobalTheory.T.isPow_of_gauss_valuation_congr_one_almost_all_primes ε X hhol l M₀ hl hM₀ hlM
  refine ⟨S₁ ∪ S₂ ∪ M₀.primeFactors, ?_⟩
  intro q hq hqS V s hFrob n k f hf hlev γ hγ
  simp only [Finset.mem_union, not_or] at hqS
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hqS
  have hqM₀ : Nat.Coprime q M₀ :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hq3 (Nat.mem_primeFactors.2 ⟨hq, h, hM₀.ne'⟩)
  have hqM : Nat.Coprime q (M₀ * l ^ k) :=
    Nat.Coprime.mul_right hqM₀ (Nat.Coprime.pow_right k (Nat.Coprime.coprime_dvd_right hlM hqM₀))
  have hM : 0 < M₀ * l ^ k := Nat.mul_pos hM₀ (pow_pos hl.pos k)
  obtain ⟨W, hDom, hGauss⟩ := GlobalTheory.KZ.ES.exists_dom_gauss ε X V
  have hY := Tower.overY_comap_sl_gal ε X ε.injective hhol
  obtain ⟨hU1, hUmul, hUinv, -, -, hUpow, -⟩ := UnClosure.un_closure ε X ε.injective hhol (l ^ n)
  have hsl : ∀ (g : GQ) (u : X.Kˣ), u ∈ X.Un (l ^ n) → ∃ v ∈ X.Un (l ^ n), (v : X.K) = X.sl g u := fun g u hu =>
    ⟨_, KmapA.un_map X (X.sl g).toRingEquiv (fun W hW => (hY W hW).1 g) _ u hu, rfl⟩
  have hgal : ∀ (t : Ω ≃ₐ[ℚ] Ω) (u : X.Kˣ), u ∈ X.Un (l ^ n) → ∃ v ∈ X.Un (l ^ n), (v : X.K) = X.gal t u :=
    fun t u hu => ⟨_, KmapA.un_map X (X.gal t) (fun W hW => (hY W hW).2 t) _ u hu, rfl⟩
  obtain ⟨f', hf', ef'⟩ := hsl (ofSL γ) f hf
  have hlev' : Lev X (M₀ * l ^ k) (f' : X.K) := ef' ▸ lev_sl hlev γ
  obtain ⟨c₁, hc₁⟩ := (hS₁ q hq hq1 V s hFrob W hDom k f f.ne_zero hlev).1
  obtain ⟨c₂, hc₂⟩ := (hS₁ q hq hq1 V s hFrob W hDom k f' f'.ne_zero hlev').2
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁
  have hc₂0 : c₂ ≠ 0 := by rintro rfl; simp at hc₂
  have hc : algebraMap Ω X.K (c₁ * c₂) ≠ 0 := (_root_.map_ne_zero _).2 (mul_ne_zero hc₁0 hc₂0)
  have hsplit : X.sl (toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) =
      X.sl (toGQ !![(q : ℤ), 0; 0, 1]) (f' : X.K) := by
    rw [toGQ_mul _ _ (by rw [γ.det_coe]; exact one_pos) (by simp [Matrix.det_fin_two, hq.pos]), Betti.toGQ_sl,
      X.sl_mul, ef']
  have hnlev := GlobalTheory.KZ.ES.lev_heckeProd ε X _ q f γ hM hq hqM hlev hγ
  obtain ⟨N, hN, eN⟩ : ∃ v ∈ X.Un (l ^ n), (v : X.K) = Nq X (M₀ * l ^ k) q f := by
    unfold Nq
    refine Finset.prod_induction _ (fun x => ∃ v ∈ X.Un (l ^ n), (v : X.K) = x) ?_ ⟨1, hU1, rfl⟩
      (fun j _ => hsl _ f hf)
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hUmul a b ha hb, rfl⟩
  obtain ⟨T, hT, eT⟩ := hsl (toGQ !![(q : ℤ), 0; 0, 1]) f' hf'
  obtain ⟨A, hA, eA⟩ := hgal s f hf
  obtain ⟨B, hB, eB⟩ := hgal s.symm f' hf'
  have hAl : Lev X (M₀ * l ^ k) (A : X.K) := eA ▸ lev_gal hM hlev s
  have hBl : Lev X (M₀ * l ^ k) (B : X.K) := eB ▸ lev_gal hM hlev' s.symm
  rw [hsplit, ← eN, ← eT] at hnlev
  rw [hsplit, ← eN, ← eT, ← ef', ← eA, ← eB]
  rw [← eN, ← eA] at hc₁
  rw [← eT, ← eB] at hc₂
  have eU : ((Units.mk0 _ hc * (N * T) * (A * B ^ q)⁻¹ : X.Kˣ) : X.K) =
      algebraMap Ω X.K (c₁ * c₂) * (N * T) / (A * B ^ q) := by
    simp [div_eq_mul_inv]
  obtain ⟨g, hg⟩ := hS₂ q hq hq2 V hFrob.1 W hGauss n k (Units.mk0 _ hc * (N * T) * (A * B ^ q)⁻¹)
    (hUmul _ _ (hUmul _ _ (const_mem_un X _ hc) (hUmul _ _ hN hT)) (hUinv _ (hUmul _ _ hA (hUpow q _ hB))))
    (by rw [eU]; exact lev_div (lev_mul (lev_const X _ _) hnlev) (lev_mul hAl (lev_pow hBl q)))
    (by
      rw [eU]
      convert val_mul_sub_one W hc₁ hc₂ using 3
      rw [map_mul]; ring)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ * c₂)⁻¹ (pow_pos hl.pos n)
  have hb0 : algebraMap Ω X.K b ≠ 0 := by
    refine (_root_.map_ne_zero _).2 ?_
    rintro rfl
    rw [zero_pow (pow_pos hl.pos n).ne'] at hb
    exact inv_ne_zero (mul_ne_zero hc₁0 hc₂0) hb.symm
  refine ⟨Units.mk0 _ hb0 * g, ?_⟩
  have hg' := congrArg (fun u : X.Kˣ => (u : X.K)) hg
  simp only [eU, Units.val_pow_eq_pow_val] at hg'
  rw [Units.val_mul, Units.val_mk0, mul_pow, ← map_pow, hb, ← hg', map_inv₀]
  have hA0 := A.ne_zero
  have hB0 := B.ne_zero
  field_simp
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
theorem solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s → ∀ (n k : ℕ) (f : X.Kˣ), f ∈ X.Un (l ^ n) → Lev X (M₀ * l ^ k) f → ∀ γ : SL(2, ℤ), DiagMod (M₀ * l ^ k) q γ → ∃ g : X.Kˣ, Nq X (M₀ * l ^ k) q f * X.sl (toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) = X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL γ) (f : X.K))) ^ q * (g : X.K) ^ (l ^ n) := by
  first | exact @GlobalTheory.KZ.ES.eichlerShimura_unit | exact GlobalTheory.KZ.ES.eichlerShimura_unit | (intros; apply GlobalTheory.KZ.ES.eichlerShimura_unit <;> assumption)

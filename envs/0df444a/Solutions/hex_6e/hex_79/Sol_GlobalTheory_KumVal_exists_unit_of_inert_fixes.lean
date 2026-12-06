-- Prove2me | solution 1 for GlobalTheory.KumVal.exists_unit_of_inert_fixes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:38.674766+00:00
-- url     : https://prove2.me/submissions/4dc0d9ba-dbbb-45c0-a2ff-50933658fd5b

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGalois
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Theorems.hex_a4.hex_72.Thm_GlobalTheory_KumVal_exists_inert_moves_root
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_inert_fixes_root_of_unit_ratio
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KumVal
namespace GlobalTheory.KumVal
theorem _root_.solution (W K Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K]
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

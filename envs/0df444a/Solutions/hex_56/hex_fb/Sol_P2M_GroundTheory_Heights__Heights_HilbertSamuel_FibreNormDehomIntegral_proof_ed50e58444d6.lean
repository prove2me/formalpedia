-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_proof_ed50e58444d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:42:09.90533+00:00
-- url     : https://prove2.me/submissions/b775a6d7-27fb-45a7-9c2f-c65e37696660

import Mathlib
import Definitions.hex_56.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomIntegral
import Definitions.hex_3f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBadPrimesFinite
import Definitions.hex_76.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormGoodPrimeIntegral
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_fa.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormDehomIntegral
import Theorems.hex_39.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
open FibreNormDehomIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace FibreNormDehomIntegral
theorem _root_.solution (hF : FibreNormBadPrimesFinite.Statement)
    (hG : FibreNormGoodPrimeIntegral.Statement) (hB : FibreNormPrimeBound.Statement) :
    FibreNormDehomIntegral.Statement := by
  classical
  intro K _ ι _ Ω _ _ y D e L q hV hBir he hL hz
  have hSf := hF K ι Ω y D e L hV hBir he hL hz
  set T := hSf.toFinset with hT
  choose! C hC using hB K ι Ω y D e L q hV hBir he hL hz
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => ((Set.Finite.mem_toFinset hSf).mp hp).1
  set M₀ : ℕ := ∏ p ∈ T, p ^ C p with hM
  have hM0 : M₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hTp p hp).ne_zero
  refine ⟨M₀, Nat.one_le_iff_ne_zero.mpr hM0, ?_⟩
  intro τ s hs j c hc

  have hcoef : ∀ m, (((M₀ : ℚ) ^ τ) * (c (Module.finrank (pullField y L) Ω)).coeff m).den = 1 := by
    intro m
    by_cases ha : (c (Module.finrank (pullField y L) Ω)).coeff m = 0
    · rw [ha, mul_zero]; rfl
    refine den_eq_one_of_padicValRat_nonneg fun p hp => ?_
    have := Fact.mk hp
    have hMq : ((M₀ : ℚ) ^ τ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM0)
    rw [padicValRat.mul hMq ha, padicValRat.pow, padicValRat.of_nat]
    by_cases hpT : p ∈ T
    · have hle : C p ≤ padicValNat p M₀ :=
        (padicValNat_dvd_iff_le hM0).mp (Finset.dvd_prod_of_mem (fun p => p ^ C p) hpT)
      have hb := hC p hp τ s hs j c hc m
      have hle' : ((C p * τ : ℕ) : ℤ) ≤ (τ : ℤ) * (padicValNat p M₀ : ℤ) := by
        push_cast
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
      linarith
    · have hgood : ¬ HasCommonZeroModP y L p hp := fun h =>
        hpT ((Set.Finite.mem_toFinset hSf).mpr ⟨hp, h⟩)
      have hg := hG K ι Ω y D e L q hV hBir he hL hz p hp hgood τ s hs j c hc m
      have : (0 : ℤ) ≤ (τ : ℤ) * (padicValNat p M₀ : ℤ) := by positivity
      linarith

  have hmem : ((M₀ : ℚ) ^ τ) • c (Module.finrank (pullField y L) Ω) ∈
      Set.range (map (Int.castRingHom ℚ) : MvPolynomial (Fin (D + 1)) ℤ → MvPolynomial (Fin (D + 1)) ℚ) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    refine ⟨(((M₀ : ℚ) ^ τ) * (c (Module.finrank (pullField y L) Ω)).coeff m).num, ?_⟩
    rw [coeff_smul, smul_eq_mul, eq_intCast]
    exact Rat.coe_int_num_of_den_eq_one (hcoef m)
  obtain ⟨F, hF'⟩ := hmem
  exact ⟨F, hF'⟩
end FibreNormDehomIntegral
end GroundTheory.Heights₂.Heights.HilbertSamuel

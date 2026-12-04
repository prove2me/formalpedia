-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_sum_altSign_archConvFun_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:20:30.591479+00:00
-- url     : https://prove2.me/submissions/cc43f78e-6385-4e81-9ae5-05d2dc093d01

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Theorems.hex_d9.hex_2c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_unipBall
import Theorems.hex_f6.hex_73.Thm_GroundTheory_Automorphic_CuspidalSpectrum_sum_altSign_archConvFun_eq
import Theorems.hex_38.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_val_inv_mul_eq
import Theorems.hex_89.hex_10.Thm_GroundTheory_Automorphic_CuspidalSpectrum_mem_unipBall_of_val_eq
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_9d.hex_75.Thm_GroundTheory_Automorphic_altSum_eq_sum
import Theorems.hex_a8.hex_f6.Thm_GroundTheory_Automorphic_exists_norm_altSum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β)
    (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (h : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (k : ℕ) (R : ℝ) :
    ∃ c : ℝ, ∀ (Y : Fin k → ArchMatrix K n), (∀ i j, Y i * Y j = 0) → (∀ i, ‖Y i‖ ≤ R) →
      ∀ (C : (Fin k → Bool) → ArchUnits K n),
        (∀ ε, ((C ε : ArchUnits K n) : ArchMatrix K n) = 1 + altPoint Y ε) → ∀ w : normOneGL K n,
        ‖∑ ε, (altSign ε : ℂ) * archConvFun ν β h ((archProj K n (C ε))⁻¹ * w)‖ ≤
          c * ∏ i, ‖Y i‖ := by
  obtain ⟨Bk, hBk⟩ := exists_norm_altSum_le hβ hβc k
  set S' := unipBall (K := K) (n := n) (k * R) *
    (Units.val : ArchUnits K n → ArchMatrix K n) ⁻¹' tsupport β
  have hS' : IsCompact S' := (isCompact_unipBall _).mul (isCompact_unitsSupport hβc hβu)
  obtain ⟨Rβ, hRβ⟩ := hS'.exists_bound_of_continuousOn
    (Units.continuous_val (M := ArchMatrix K n)).continuousOn
  obtain ⟨Mh, hMh⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  set Bk' := max Bk 0
  set Rβ' := max Rβ 0
  set Mh' := max Mh 0
  refine ⟨Bk' * Rβ' ^ k * Mh' * ν.real S', fun Y hY hR C hC w => ?_⟩
  rw [sum_altSign_archConvFun_eq ν hβ.continuous hβc hβu h hY hC w]
  have hpt : ∀ A : ArchUnits K n, ‖((altSum k β (fun i => -(Y i * (A : ArchMatrix K n)))
      (A : ArchMatrix K n) : ℝ) : ℂ) * h ((archProj K n A)⁻¹ * w)‖ ≤
      S'.indicator (fun _ => Bk' * (∏ i, ‖Y i‖) * Rβ' ^ k * Mh') A := by
    intro A
    by_cases hA : A ∈ S'
    · rw [indicator_of_mem hA, norm_mul, Complex.norm_real]
      refine mul_le_mul ?_ ((hMh _).trans (le_max_left _ _)) (norm_nonneg _) ?_
      · refine (hBk _ _).trans ?_
        have hA' : ‖(A : ArchMatrix K n)‖ ≤ Rβ' := (hRβ A hA).trans (le_max_left _ _)
        have hprod : ∏ i, ‖-(Y i * (A : ArchMatrix K n))‖ ≤ (∏ i, ‖Y i‖) * Rβ' ^ k := by
          rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_neg]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hA' (norm_nonneg _))
        calc Bk * ∏ i, ‖-(Y i * (A : ArchMatrix K n))‖
            ≤ Bk' * ∏ i, ‖-(Y i * (A : ArchMatrix K n))‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Finset.prod_nonneg fun i _ => norm_nonneg _)
          _ ≤ Bk' * ((∏ i, ‖Y i‖) * Rβ' ^ k) :=
              mul_le_mul_of_nonneg_left hprod (le_max_right _ _)
          _ = Bk' * (∏ i, ‖Y i‖) * Rβ' ^ k := by ring
      · exact mul_nonneg (mul_nonneg (le_max_right _ _)
          (Finset.prod_nonneg fun i _ => norm_nonneg _)) (pow_nonneg (le_max_right _ _) _)
    · rw [indicator_of_notMem hA]
      have hzero : altSum k β (fun i => -(Y i * (A : ArchMatrix K n))) (A : ArchMatrix K n) = 0 := by
        rw [altSum_eq_sum]
        refine Finset.sum_eq_zero fun ε _ => ?_
        rw [← val_inv_mul_eq hY (hC ε) A]
        by_cases hs : (((C ε)⁻¹ * A : ArchUnits K n) : ArchMatrix K n) ∈ tsupport β
        · exact absurd ⟨C ε, mem_unipBall_of_val_eq hY hR (hC ε), _, hs, mul_inv_cancel_left _ _⟩ hA
        · rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]
      rw [hzero, Complex.ofReal_zero, zero_mul, norm_zero]
  calc ‖∫ A : ArchUnits K n, ((altSum k β (fun i => -(Y i * (A : ArchMatrix K n)))
        (A : ArchMatrix K n) : ℝ) : ℂ) * h ((archProj K n A)⁻¹ * w) ∂ν‖
      ≤ ∫ A, S'.indicator (fun _ => Bk' * (∏ i, ‖Y i‖) * Rβ' ^ k * Mh') A ∂ν :=
        norm_integral_le_of_norm_le ((integrableOn_const hS'.measure_lt_top.ne).integrable_indicator
          hS'.measurableSet) (Eventually.of_forall hpt)
    _ = Bk' * (∏ i, ‖Y i‖) * Rβ' ^ k * Mh' * ν.real S' := by
        rw [integral_indicator hS'.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    _ = Bk' * Rβ' ^ k * Mh' * ν.real S' * ∏ i, ‖Y i‖ := by ring
end GroundTheory.Automorphic.CuspidalSpectrum

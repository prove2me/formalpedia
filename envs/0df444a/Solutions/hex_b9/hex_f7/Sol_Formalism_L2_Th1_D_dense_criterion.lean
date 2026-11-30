-- Prove2me | solution 1 for Formalism.L2.Th1.D.dense_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:40.728731+00:00
-- url     : https://prove2.me/submissions/e05322ab-ee36-4613-9abc-58b8c9190480

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_81.hex_5b.Thm_Formalism_L2_Th1_D_GaussNormEstimates_two_not_dvd
import Theorems.hex_2e.hex_6f.Thm_Formalism_L2_Th1_D_GaussNormEstimates_rt_sq
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_Th1_D_GaussNormEstimates_omega_eq
import Theorems.hex_bc.hex_3a.Thm_Formalism_L2_Th1_D_GaussNormEstimates_not_dvd_of_inert
import Theorems.hex_2a.hex_dd.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normK
import Theorems.hex_b9.hex_01.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normKZ_lt
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normKZ_one
import Theorems.hex_ca.hex_b4.Thm_Formalism_L2_Th1_D_sqrt_in_unramified_completion
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e4.hex_bd.Thm_Formalism_L2_Th1_D_KF_l_inv_lt_one
import Theorems.hex_79.hex_35.Thm_Formalism_L2_Th1_D_fixedIsLimit
import Theorems.hex_cb.hex_73.Thm_Formalism_L2_Th1_D_sigmaIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open GaussNormEstimates
namespace Formalism.L2.Th1.D
theorem _root_.solution : DenseOK := by
  intro dK hsq h4 l _ h5 hin ι σ hσ α hα hfix ε hε
  have h2 : 2 < l := by omega
  obtain ⟨hwm, hws⟩ := sqrt_in_unramified_completion dK hsq h4 l h5 hin ι
  set w : MaximalUnramifiedExtension l := ⟨ι (omegaK dK), hwm⟩ with hwdef
  have hw : σ w = 1 - w := hws σ hσ w rfl
  have hiso : ∀ a : MaximalUnramifiedExtension l, ‖σ a‖ = ‖a‖ := sigmaIsom (MaximalUnramifiedExtension l) l σ hσ

  have hR2 : (w + w - 1) ^ 2 = ((-(dK : ℤ) : ℤ) : MaximalUnramifiedExtension l) := by
    apply Subtype.ext
    push_cast
    have h0 : ι (omegaK dK) + ι (omegaK dK) - 1 = ι (rt dK) := by
      rw [← omega_eq, map_sub, map_mul, map_ofNat, map_one]; ring
    rw [hwdef]
    simp only
    rw [h0, ← map_pow, rt_sq]; simp
  set R : MaximalUnramifiedExtension l := w + w - 1 with hRdef
  have hσR : σ R = -R := by
    rw [hRdef]; simp only [map_sub, map_add, map_one, hw]; ring
  have hR1 : ‖R‖ = 1 := by
    have h1 : ‖R‖ ^ 2 = 1 := by rw [← norm_pow, hR2, normKZ_one (not_dvd_of_inert hin)]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  have hR0 : R ≠ 0 := by
    intro h; rw [h, norm_zero] at hR1; exact zero_ne_one hR1
  have hn2 : ‖(2 : MaximalUnramifiedExtension l)‖ = 1 := by
    have := normKZ_one (l := l) (two_not_dvd h2)
    simpa using this
  have hw1 : ‖w‖ ≤ 1 := by
    have h0 : w = (1 + R) / 2 := by rw [hRdef]; ring
    rw [h0, norm_div, hn2, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hR1.le)

  set n0 : MaximalUnramifiedExtension l := (α - σ α) / R with hn0
  set m0 : MaximalUnramifiedExtension l := α - n0 * w with hm0
  have hn0R : n0 * R = α - σ α := by rw [hn0]; field_simp
  have hσn0 : σ n0 = n0 := by
    rw [hn0, map_div₀, map_sub, hfix, hσR]
    field_simp
    ring
  have hσm0 : σ m0 = m0 := by
    rw [hm0, map_sub, map_mul, hσn0, hw]
    have : R = w + w - 1 := hRdef
    rw [this] at hn0R
    linear_combination hn0R
  have hn01 : ‖n0‖ ≤ 1 := by
    rw [hn0, norm_div, hR1, div_one, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα.le ?_)
    rw [norm_neg, hiso, hα]
  have hm01 : ‖m0‖ ≤ 1 := by
    rw [hm0, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα.le ?_)
    rw [norm_neg, norm_mul]
    exact mul_le_one₀ hn01 (norm_nonneg _) hw1

  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε zero_lt_one) (KF.l_inv_lt_one l)
  rw [inv_pow] at hk
  obtain ⟨m, hm⟩ := fixedIsLimit (MaximalUnramifiedExtension l) l σ hσ m0 hm01 hσm0 k
  obtain ⟨n, hn⟩ := fixedIsLimit (MaximalUnramifiedExtension l) l σ hσ n0 hn01 hσn0 k
  set β : MaximalUnramifiedExtension l := (m : MaximalUnramifiedExtension l) + (n : MaximalUnramifiedExtension l) * w with hβ
  have hβα : ‖β - α‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
    have h0 : β - α = -(m0 - m) + -(n0 - n) * w := by rw [hβ, hm0]; ring
    rw [h0]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
    rw [norm_mul, norm_neg]
    calc ‖n0 - n‖ * ‖w‖ ≤ ((l : ℝ) ^ k)⁻¹ * 1 :=
          mul_le_mul hn hw1 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hβ1 : ‖β‖ = 1 :=
    norm_one_of_close (lt_of_le_of_lt hβα (lt_of_lt_of_le hk (min_le_right _ _))) hα
  have hσβ : σ β = (m : MaximalUnramifiedExtension l) + (n : MaximalUnramifiedExtension l) * (1 - w) := by
    rw [hβ, map_add, map_mul, map_natCast, map_natCast, hw]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (dK : ℤ) + 1 = 4 * q := ⟨((dK : ℤ) + 1) / 4, by omega⟩
  have hq' : ((dK : ℤ) + 1) / 4 = q := by omega
  have hwq : w * (1 - w) = (q : MaximalUnramifiedExtension l) := by
    have h40 : (4 : MaximalUnramifiedExtension l) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h40
    have h1 : ((dK : MaximalUnramifiedExtension l)) + 1 = 4 * (q : MaximalUnramifiedExtension l) := by exact_mod_cast congrArg (fun z : ℤ => (z : MaximalUnramifiedExtension l)) hq
    have h3 := hR2
    rw [hRdef] at h3
    push_cast at h3
    linear_combination (-1 : MaximalUnramifiedExtension l) * h3 + h1
  have hnorm : β * σ β = ((normInt dK m n : ℤ) : MaximalUnramifiedExtension l) := by
    rw [hσβ, hβ]
    unfold normInt
    rw [hq']
    push_cast
    linear_combination ((n : MaximalUnramifiedExtension l)) ^ 2 * hwq
  refine ⟨(m : ℤ), (n : ℤ), ?_, ?_⟩
  · intro hd
    have h1 := normKZ_lt.2 hd
    rw [← hnorm, norm_mul, hiso, hβ1] at h1
    norm_num at h1
  · have h0 : ι (((m : ℤ) : ℂ) + ((n : ℤ) : ℂ) * omegaK dK) - (α : ℂ_[l]) = ((β - α : MaximalUnramifiedExtension l) : ℂ_[l]) := by
      rw [hβ, hwdef]; push_cast
      simp
    rw [h0, ← normK]
    exact lt_of_le_of_lt hβα (lt_of_lt_of_le hk (min_le_left _ _))
end Formalism.L2.Th1.D

-- Prove2me | solution 1 for LiCriterion.weighted_paired_sum_formula_of_mtest_and_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:02:56.99216+00:00
-- url     : https://prove2.me/submissions/bd314e06-d82b-40b3-b0a1-f17c11fb0164

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_54.hex_57.Thm_LiCriterion_deriv_iterate_tendsto_of_uniform
import Theorems.hex_23.hex_0c.Thm_LiCriterion_deriv_one_div_one_sub
import Theorems.hex_a6.hex_e7.Thm_LiCriterion_deriv_xiPairedLinearFactor
import Theorems.hex_80.hex_43.Thm_LiCriterion_eventually_le_norm_of_summable_inv_norm_sq_withMultiplicity
import Theorems.hex_17.hex_67.Thm_LiCriterion_exists_increasing_finite_cover_zeros_with_multiplicity
import Theorems.hex_58.hex_ef.Thm_LiCriterion_inv_norm_mul_pairedZero_le_of_two_le_norm
import Theorems.hex_75.hex_dd.Thm_LiCriterion_iteratedDeriv_finset_sum
import Theorems.hex_5a.hex_6b.Thm_LiCriterion_logDeriv_eq_rootLogDeriv
import Theorems.hex_7c.hex_dd.Thm_LiCriterion_phi_analytic
import Theorems.hex_6d.hex_6b.Thm_LiCriterion_summable_Li_paired_summand_withMultiplicity_of_genus_one
import Theorems.hex_98.hex_f6.Thm_LiCriterion_summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus
import Theorems.hex_ca.hex_e2.Thm_LiCriterion_taylorCoeff_xiPairedLinearFactor
import Theorems.hex_f8.hex_85.Thm_LiCriterion_taylorCoeff_xi_sq
import Theorems.hex_ff.hex_f1.Thm_LiCriterion_tsum_Li_paired_summand_withMultiplicity_eq_weighted_tsum
import Theorems.hex_3e.hex_c4.Thm_LiCriterion_xiPairedLinearFactor_differentiable
import Theorems.hex_4b.hex_00.Thm_LiCriterion_xiPairedLinearFactor_phi_differentiableOn_ball
import Theorems.hex_41.hex_b3.Thm_LiCriterion_xiPairedLinearFactor_phi_ne_zero_of_separation
import Theorems.hex_fb.hex_d7.Thm_LiCriterion_xiPairedLinearFactor_phi_sub_one
import Theorems.hex_3e.hex_3e.Thm_LiCriterion_xi_nonzero_away_from_nontrivial_zeros
import Theorems.hex_74.hex_1a.Thm_LiCriterion_xi_sq_factorization_pairedLinear_withMultiplicity_of_weighted_genus
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hsep : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      (z ≠ 1) ∧ (∀ ρ : NontrivialZero, z ≠ 1 - 1 / ρ.val))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
            (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by
  intro n
  classical
  have hsigma_genus := summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus hgenus
  obtain ⟨T, monoT, coverT⟩ := exists_increasing_finite_cover_zeros_with_multiplicity
  obtain ⟨r, hrpos, hr_lt_one, havoid⟩ := hsep
  let K : Set ℂ := Metric.ball (0 : ℂ) r
  have h0K : (0 : ℂ) ∈ K := Metric.mem_ball_self hrpos
  let fac : XiZeroWithMultiplicity → ℂ → ℂ :=
    fun i z => xiPairedLinearFactor i.1 (1 / (1 - z))
  let term : XiZeroWithMultiplicity → ℂ → ℂ := fun i z => logDeriv (fac i) z
  let B : ℝ := 2 * ((1 : ℝ) / (1 - r)) + 1
  let Cfac : ℝ := 2 * ((1 : ℝ) / (1 - r)) ^ 2
  let C : ℝ := 4 * B * ((1 : ℝ) / (1 - r)) ^ 2
  let u : XiZeroWithMultiplicity → ℝ := fun i => C * ((1 : ℝ) / ‖i.1.val‖ ^ 2)
  have hu : Summable u := by
    simpa [u] using (hsigma_genus.mul_left C)
  have hlarge :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, (2 : ℝ) ≤ ‖i.1.val‖ :=
    eventually_le_norm_of_summable_inv_norm_sq_withMultiplicity hsigma_genus (R := 2) (by norm_num)
  have hfac_sub_bound :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, ∀ z ∈ K,
        ‖fac i z - (1 : ℂ)‖ ≤ Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
    filter_upwards [hlarge] with i hi z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have h_inv_bound : ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ≤ (1 : ℝ) / (1 - r) := by
      have hz_norm : ‖z‖ < r := by simpa [K, Metric.mem_ball, dist_eq_norm] using hz
      have h1 : (1 - r) ≤ ‖(1 : ℂ) - z‖ := by
        have htmp : (1 : ℝ) - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
          simpa using (norm_sub_norm_le (1 : ℂ) z)
        have hle : (1 : ℝ) - r ≤ (1 : ℝ) - ‖z‖ := by linarith [hz_norm.le]
        exact le_trans hle htmp
      have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
      have hrecip : (1 : ℝ) / ‖(1 : ℂ) - z‖ ≤ (1 : ℝ) / ((1 : ℝ) - r) :=
        one_div_le_one_div_of_le hpos h1
      simpa [div_eq_mul_inv] using hrecip
    have h_inv_sq : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ ≤ ((1 : ℝ) / (1 - r)) ^ 2 := by
      have : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ = ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ^ 2 := by
        simp [pow_two]
      rw [this]
      have hnonneg : 0 ≤ ‖(1 : ℂ) / ((1 : ℂ) - z)‖ := by positivity
      have hnonneg' : 0 ≤ (1 : ℝ) / (1 - r) := by
        have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        exact div_nonneg (by norm_num) hpos.le
      simpa [pow_two] using mul_le_mul h_inv_bound h_inv_bound hnonneg hnonneg'
    have hz_norm_le_one : ‖z‖ ≤ (1 : ℝ) := by
      have hz_norm : ‖z‖ < r := by simpa [K, Metric.mem_ball, dist_eq_norm] using hz
      linarith [hr_lt_one]
    have hprod_bound := inv_norm_mul_pairedZero_le_of_two_le_norm i.1 hi
    calc
      ‖fac i z - (1 : ℂ)‖
          = ‖z / ((i.1.val * (pairedZero i.1).val) * ((1 : ℂ) - z) ^ 2)‖ := by
              rw [xiPairedLinearFactor_phi_sub_one hz1 i.1]
      _ = ‖z‖ * ((1 : ℝ) / ‖(i.1.val : ℂ) * (pairedZero i.1).val‖) *
            ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ := by
              rw [norm_div, norm_mul, norm_div]
              have hmul_ne : ‖(i.1.val : ℂ) * (pairedZero i.1).val‖ ≠ 0 := by
                refine norm_ne_zero_iff.2 ?_
                exact mul_ne_zero
                  (NontrivialZero.ne_zero i.1) (NontrivialZero.ne_zero (pairedZero i.1))
              have hpow_ne : ‖((1 : ℂ) - z) ^ 2‖ ≠ 0 := by
                refine norm_ne_zero_iff.2 ?_
                refine pow_ne_zero 2 ?_
                exact sub_ne_zero.mpr hz1.symm
              field_simp [hmul_ne, hpow_ne]
              simp
      _ ≤ ‖z‖ * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) *
            ((1 : ℝ) / (1 - r)) ^ 2 := by
              gcongr
      _ ≤ (1 : ℝ) * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) *
            ((1 : ℝ) / (1 - r)) ^ 2 := by
              gcongr
      _ = Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
            simp [Cfac]
            ring
  have hsmallCfac :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite,
        Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2) ≤ (1 / 2 : ℝ) := by
    have ht :
        Filter.Tendsto (fun i : XiZeroWithMultiplicity => Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2))
          Filter.cofinite (𝓝 (0 : ℝ)) :=
      (hsigma_genus.mul_left Cfac).tendsto_cofinite_zero
    exact ht.eventually_le_const (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
  have hbound :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, ∀ z ∈ K, ‖term i z‖ ≤ u i := by
    filter_upwards [hlarge, hsmallCfac, hfac_sub_bound] with i hi hsmall hfac_sub z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h_inv_bound : ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ≤ (1 : ℝ) / (1 - r) := by
      have hz_norm : ‖z‖ < r := by simpa [K, Metric.mem_ball, dist_eq_norm] using hz
      have h1 : (1 - r) ≤ ‖(1 : ℂ) - z‖ := by
        have htmp : (1 : ℝ) - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
          simpa using (norm_sub_norm_le (1 : ℂ) z)
        have hle : (1 : ℝ) - r ≤ (1 : ℝ) - ‖z‖ := by linarith [hz_norm.le]
        exact le_trans hle htmp
      have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
      have hrecip : (1 : ℝ) / ‖(1 : ℂ) - z‖ ≤ (1 : ℝ) / ((1 : ℝ) - r) :=
        one_div_le_one_div_of_le hpos h1
      simpa [div_eq_mul_inv] using hrecip
    have h_inv_sq : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ ≤ ((1 : ℝ) / (1 - r)) ^ 2 := by
      have : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ = ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ^ 2 := by
        simp [pow_two]
      rw [this]
      have hnonneg : 0 ≤ ‖(1 : ℂ) / ((1 : ℂ) - z)‖ := by positivity
      have hnonneg' : 0 ≤ (1 : ℝ) / (1 - r) := by
        have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        exact div_nonneg (by norm_num) hpos.le
      simpa [pow_two] using mul_le_mul h_inv_bound h_inv_bound hnonneg hnonneg'
    have hB :
        ‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - (1 : ℂ)‖ ≤ B := by
      have htri :
          ‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - (1 : ℂ)‖
            ≤ ‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z))‖ + ‖(1 : ℂ)‖ := by
              simpa [sub_eq_add_neg] using
                (norm_add_le ((2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z))) (-(1 : ℂ)))
      have htwo : ‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z))‖ =
          (2 : ℝ) * ‖(1 : ℂ) / ((1 : ℂ) - z)‖ := by
        simp
      have hone : ‖(1 : ℂ)‖ = (1 : ℝ) := by norm_num
      dsimp [B]
      rw [htwo, hone] at htri
      linarith
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
      positivity
    have hfac_sub' : ‖fac i z - (1 : ℂ)‖ ≤ (1 / 2 : ℝ) := le_trans (hfac_sub z hz) hsmall
    have hfac_norm : (1 / 2 : ℝ) ≤ ‖fac i z‖ := by
      have htri : (1 : ℝ) - ‖fac i z‖ ≤ ‖(1 : ℂ) - fac i z‖ := by
        simpa [norm_one] using (norm_sub_norm_le (1 : ℂ) (fac i z))
      have htri' : (1 : ℝ) - ‖fac i z‖ ≤ ‖fac i z - (1 : ℂ)‖ := by
        simpa [norm_sub_rev] using htri
      have : (1 : ℝ) - ‖fac i z‖ ≤ (1 / 2 : ℝ) := le_trans htri' hfac_sub'
      linarith
    have hdf :
        deriv (fac i) z =
          (deriv (xiPairedLinearFactor i.1) ((1 : ℂ) / ((1 : ℂ) - z))) *
            deriv (fun w : ℂ => (1 : ℂ) / ((1 : ℂ) - w)) z := by
      have h_outer : DifferentiableAt ℂ (xiPairedLinearFactor i.1) ((1 : ℂ) / ((1 : ℂ) - z)) :=
        (xiPairedLinearFactor_differentiable i.1).differentiableAt
      have h_inner : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / ((1 : ℂ) - w)) z := by
        apply DifferentiableAt.div
        · exact differentiableAt_const (c := (1 : ℂ))
        · exact (DifferentiableAt.sub (differentiableAt_const (c := (1 : ℂ))) differentiableAt_id)
        · exact hzsub
      simpa [fac, Function.comp_def] using (deriv_comp z h_outer h_inner)
    have hderiv_bound :
        ‖deriv (fac i) z‖ ≤
          (2 : ℝ) * B * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
      rw [hdf, deriv_xiPairedLinearFactor, deriv_one_div_one_sub hzsub]
      calc
        ‖(((2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - 1) /
              (i.1.val * (pairedZero i.1).val)) *
            ((1 : ℂ) / ((1 : ℂ) - z) ^ 2)‖
            =
          ‖(((2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - 1) /
              (i.1.val * (pairedZero i.1).val))‖ *
            ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ := by
              simp
        _ = (‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - 1‖ *
              ((1 : ℝ) / ‖(i.1.val : ℂ) * (pairedZero i.1).val‖)) *
            ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ := by
              rw [norm_div]
              ring
        _ ≤ (B * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2))) * ((1 : ℝ) / (1 - r)) ^ 2 := by
              have hprod_nonneg : 0 ≤ B * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) := by
                exact mul_nonneg hB_nonneg (by positivity)
              have h_inner :
                  (‖(2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - z)) - 1‖ *
                      ((1 : ℝ) / ‖(i.1.val : ℂ) * (pairedZero i.1).val‖)) *
                      ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖
                    ≤ (B * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2))) *
                        ((1 : ℝ) / (1 - r)) ^ 2 := by
                refine mul_le_mul ?_ h_inv_sq (by positivity) hprod_nonneg
                refine mul_le_mul hB (inv_norm_mul_pairedZero_le_of_two_le_norm i.1 hi)
                  (by positivity) hB_nonneg
              exact h_inner
        _ = (2 : ℝ) * B * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
              ring
    have hinv_fac : ‖(fac i z)⁻¹‖ ≤ (2 : ℝ) := by
      have hpos_half : 0 < (1 / 2 : ℝ) := by norm_num
      have h := one_div_le_one_div_of_le hpos_half hfac_norm
      simpa [one_div] using (show (1 : ℝ) / ‖fac i z‖ ≤ (2 : ℝ) from by simpa using h)
    have : ‖term i z‖ ≤ u i := by
      unfold term logDeriv
      have hmul :
          ‖deriv (fac i) z / fac i z‖ = ‖deriv (fac i) z‖ * ‖(fac i z)⁻¹‖ := by
        simp [div_eq_mul_inv]
      have hbound_nonneg :
          0 ≤ (2 : ℝ) * B * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
        dsimp [B]
        have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        positivity
      have hprod :
          ‖deriv (fac i) z‖ * ‖(fac i z)⁻¹‖ ≤
            ((2 : ℝ) * B * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) * (2 : ℝ) :=
        mul_le_mul hderiv_bound hinv_fac (by positivity) hbound_nonneg
      calc
        ‖deriv (fac i) z / fac i z‖
            = ‖deriv (fac i) z‖ * ‖(fac i z)⁻¹‖ := hmul
        _ ≤ ((2 : ℝ) * B * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) * (2 : ℝ) := hprod
        _ = u i := by
              simp [u, C]
              ring
    simpa using this
  have hsum_unif :
      TendstoUniformlyOn
        (fun t : Finset XiZeroWithMultiplicity => fun z => ∑ i ∈ t, term i z)
        (fun z => ∑' i : XiZeroWithMultiplicity, term i z)
        atTop K :=
    tendstoUniformlyOn_tsum_of_cofinite_eventually hu hbound
  have hT_atTop :
      Filter.Tendsto T atTop (atTop : Filter (Finset XiZeroWithMultiplicity)) := by
    apply Monotone.tendsto_atTop_finset monoT
    intro i
    have : i ∈ (⋃ n, (T n : Set XiZeroWithMultiplicity)) := by
      simp [coverT]
    simpa [Set.mem_iUnion] using this
  have hsum_unif_T :
      TendstoUniformlyOn
        (fun k : ℕ => fun z => ∑ i ∈ T k, term i z)
        (fun z => ∑' i : XiZeroWithMultiplicity, term i z)
        atTop K :=
    hsum_unif.seq_tendstoUniformlyOn T hT_atTop
  have h_partial_eq : ∀ k, Set.EqOn
      (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
      (fun z => ∑ i ∈ T k, term i z) K := by
    intro k z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
    have hfac_ne : ∀ i ∈ T k, fac i z ≠ 0 := by
      intro i hi
      exact xiPairedLinearFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid i.1
    have hfac_diff : ∀ i ∈ T k, DifferentiableAt ℂ (fac i) z := by
      intro i hi
      have hWithin : DifferentiableWithinAt ℂ (fac i) K z :=
        (xiPairedLinearFactor_phi_differentiableOn_ball (r := r) hr_lt_one i.1) z hz
      exact hWithin.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    simpa [term, fac, logDeriv_eq_rootLogDeriv] using
      (_root_.logDeriv_prod (s := T k) (f := fac) (x := z) hfac_ne hfac_diff)
  have h_limit_eq : Set.EqOn
      (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
      (fun z => ∑' i : XiZeroWithMultiplicity, term i z) K := by
    intro z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
    obtain ⟨b₂, hξ₂⟩ :=
      xi_sq_factorization_pairedLinear_withMultiplicity_of_weighted_genus hgenus hhad
    have hφ :
        (fun w => (riemannXi (1 / (1 - w))) ^ 2)
          = fun w => Complex.exp b₂ * ∏' i : XiZeroWithMultiplicity, fac i w := by
      funext w
      simpa [fac] using (hξ₂ (1 / (1 - w)))
    have h_drop :
        logDeriv (fun w => Complex.exp b₂ * (∏' i : XiZeroWithMultiplicity, fac i w)) z
          = logDeriv (fun w => ∏' i : XiZeroWithMultiplicity, fac i w) z := by
      simpa [logDeriv, _root_.logDeriv, _root_.logDeriv_apply] using
        (_root_.logDeriv_const_mul (x := z) (a := Complex.exp b₂)
          (f := fun w => ∏' i : XiZeroWithMultiplicity, fac i w) (ha := Complex.exp_ne_zero b₂))
    have hm : Summable (fun i : XiZeroWithMultiplicity => logDeriv (fac i) z) := by
      have hbound_z :
          ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, ‖term i z‖ ≤ u i := by
        filter_upwards [hbound] with i hi using hi z hz
      exact Summable.of_norm_bounded_eventually hu hbound_z
    have hf_ne : ∀ i : XiZeroWithMultiplicity, fac i z ≠ 0 :=
      fun i => xiPairedLinearFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid i.1
    have hd : ∀ i : XiZeroWithMultiplicity, DifferentiableOn ℂ (fac i) K := fun i =>
      xiPairedLinearFactor_phi_differentiableOn_ball (r := r) hr_lt_one i.1
    have htend : MultipliableLocallyUniformlyOn fac K := by
      let g : XiZeroWithMultiplicity → ℂ → ℂ := fun i w => fac i w - 1
      have hu' : Summable (fun i : XiZeroWithMultiplicity => Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) := by
        simpa [Cfac] using (hsigma_genus.mul_left Cfac)
      have hbound_g :
          ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, ∀ w ∈ K,
            ‖g i w‖ ≤ Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
        filter_upwards [hfac_sub_bound] with i hi w hw
        simpa [g] using hi w hw
      have hcts : ∀ i : XiZeroWithMultiplicity, ContinuousOn (g i) K := by
        intro i
        have hdiff : DifferentiableOn ℂ (fac i) K :=
          xiPairedLinearFactor_phi_differentiableOn_ball (r := r) hr_lt_one i.1
        simpa [g, Pi.sub_def] using (hdiff.continuousOn.sub continuousOn_const)
      have ht : MultipliableLocallyUniformlyOn (fun i w ↦ (1 : ℂ) + g i w) K :=
        Summable.multipliableLocallyUniformlyOn_one_add
          (K := K) Metric.isOpen_ball hu' hbound_g hcts
      simpa [g, fac, sub_eq_add_neg] using ht
    have hnez : (∏' i : XiZeroWithMultiplicity, fac i z) ≠ 0 := by
      let g : XiZeroWithMultiplicity → ℂ := fun i => fac i z - 1
      have hdom :
          Summable (fun i : XiZeroWithMultiplicity => Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) := by
        simpa [Cfac] using (hsigma_genus.mul_left Cfac)
      have hsum_g : Summable g := by
        have hbound_z :
            ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite,
              ‖g i‖ ≤ Cfac * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
          filter_upwards [hfac_sub_bound] with i hi
          simpa [g] using hi z hz
        exact Summable.of_norm_bounded_eventually hdom hbound_z
      have hterm_ne : ∀ i : XiZeroWithMultiplicity, (1 : ℂ) + g i ≠ 0 := by
        intro i
        have hne : fac i z ≠ 0 := by
          simpa [fac] using
            xiPairedLinearFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid i.1
        simpa [g, sub_eq_add_neg] using hne
      have hprod_ne :
          (∏' i : XiZeroWithMultiplicity, ((1 : ℂ) + g i)) ≠ 0 :=
        _root_.tprod_one_add_ne_zero_of_summable (ι := XiZeroWithMultiplicity) (R := ℂ)
          (f := g) (hf := hterm_ne) (hu := hsum_g.norm)
      have hprod_eq :
          (∏' i : XiZeroWithMultiplicity, ((1 : ℂ) + g i))
            = ∏' i : XiZeroWithMultiplicity, fac i z := by
        refine tprod_congr ?_
        intro i
        simp [g, sub_eq_add_neg]
      simpa [hprod_eq] using hprod_ne
    have h_log :
        logDeriv (fun w => ∏' i : XiZeroWithMultiplicity, fac i w) z
          = ∑' i : XiZeroWithMultiplicity, logDeriv (fac i) z := by
      let s : Set ℂ := K
      have hs : IsOpen s := Metric.isOpen_ball
      simpa [s, logDeriv_eq_rootLogDeriv] using
        (logDeriv_tprod_eq_tsum
          (ι := XiZeroWithMultiplicity) (s := s) hs (x := z) (hx := hz) (f := fac)
          (hf := fun i => hf_ne i)
          (hd := fun i => hd i)
          (hm := hm) (htend := htend) (hnez := hnez))
    calc
      logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)) z
          =
            logDeriv
              (fun w => Complex.exp b₂ * (∏' i : XiZeroWithMultiplicity, fac i w)) z := by
              have hphi_def :
                  phi (fun s : ℂ => (riemannXi s) ^ 2) =
                    fun w => (riemannXi (1 / (1 - w))) ^ 2 := by
                funext w
                rfl
              calc
                logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)) z
                    = logDeriv (fun w => (riemannXi (1 / (1 - w))) ^ 2) z := by
                        simp [hphi_def]
                _ =
                    logDeriv
                      (fun w => Complex.exp b₂ * (∏' i : XiZeroWithMultiplicity, fac i w)) z := by
                        have := congrArg (fun F : ℂ → ℂ => logDeriv F z) hφ
                        simpa [one_div] using this
      _ = logDeriv (fun w => ∏' i : XiZeroWithMultiplicity, fac i w) z := h_drop
      _ = ∑' i : XiZeroWithMultiplicity, term i z := by
            simpa [term] using h_log
  have hunif :
      TendstoUniformlyOn
        (fun k z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
        (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
        atTop K := by
    have hunif_term :
        TendstoUniformlyOn (fun k : ℕ => fun z => ∑ i ∈ T k, term i z)
          (fun z => ∑' i : XiZeroWithMultiplicity, term i z) atTop K := hsum_unif_T
    have hunif' :
        TendstoUniformlyOn (fun k z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
          (fun z => ∑' i : XiZeroWithMultiplicity, term i z) atTop K := by
      refine hunif_term.congr (Filter.Eventually.of_forall ?_)
      intro k
      exact (h_partial_eq k).symm
    exact hunif'.congr_right h_limit_eq.symm
  have han_limit :
      AnalyticOnNhd ℂ (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2))) K := by
    intro z hz
    have hz' : ‖z‖ < 1 := by
      have : ‖z‖ < r := by
        simpa [K, Metric.mem_ball, dist_eq_norm] using hz
      exact lt_of_lt_of_le this hr_lt_one.le
    have hf_entire : Differentiable ℂ (fun s : ℂ => (riemannXi s) ^ 2) := xi_entire.pow 2
    have hphi_an : AnalyticAt ℂ (phi (fun s : ℂ => (riemannXi s) ^ 2)) z :=
      phi_analytic hf_entire hz'
    have hphi_ne : phi (fun s : ℂ => (riemannXi s) ^ 2) z ≠ 0 := by
      have hneq : ∀ ρ : NontrivialZero, (1 / (1 - z) : ℂ) ≠ ρ.val := by
        intro ρ hEq
        have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
        have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
        have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
        have : z = 1 - 1 / (ρ.val : ℂ) := by
          have h1 : (ρ.val : ℂ) * ((1 : ℂ) - z) = 1 := by
            calc
              (ρ.val : ℂ) * ((1 : ℂ) - z) = (1 / (1 - z) : ℂ) * ((1 : ℂ) - z) := by
                    simp [hEq]
              _ = 1 := by field_simp [hzsub]
          have h2 : (1 : ℂ) - z = (1 : ℂ) / ρ.val := by
            apply (eq_div_iff hρ0).2
            simpa [mul_comm] using h1
          calc
            z = 1 - ((1 : ℂ) - z) := by ring
            _ = 1 - 1 / (ρ.val : ℂ) := by simp [h2]
        exact (havoid z hz).2 ρ this
      have hxi_ne : riemannXi (1 / (1 - z) : ℂ) ≠ 0 :=
        xi_nonzero_away_from_nontrivial_zeros (w := (1 / (1 - z) : ℂ)) hneq
      simpa [phi] using pow_ne_zero 2 hxi_ne
    have : AnalyticAt ℂ (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2))) z := by
      unfold logDeriv
      apply AnalyticAt.fun_div
      · exact hphi_an.deriv
      · exact hphi_an
      · exact hphi_ne
    exact this
  have han_partial :
      ∀ k, AnalyticOnNhd ℂ (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z) K := by
    intro k z hz
    have hprod_diff :
        DifferentiableOn ℂ (fun w : ℂ => ∏ i ∈ T k, fac i w) K := by
      refine DifferentiableOn.fun_finsetProd (u := T k) ?_
      intro i hi
      exact xiPairedLinearFactor_phi_differentiableOn_ball (r := r) hr_lt_one i.1
    have hprod_an : AnalyticAt ℂ (fun w : ℂ => ∏ i ∈ T k, fac i w) z :=
      (hprod_diff.analyticOnNhd Metric.isOpen_ball z hz)
    have hprod_ne : (∏ i ∈ T k, fac i z) ≠ 0 := by
      have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
      have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
      refine Finset.prod_ne_zero_iff.2 ?_
      intro i hi
      exact xiPairedLinearFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid i.1
    unfold logDeriv
    apply AnalyticAt.fun_div
    · exact hprod_an.deriv
    · exact hprod_an
    · exact hprod_ne
  have hcoeff :
      Filter.Tendsto
          (fun k => (deriv^[n] (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)) 0 / n.factorial)
          atTop
          (𝓝 ((deriv^[n] (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))) 0 / n.factorial)) :=
    deriv_iterate_tendsto_of_uniform
      (f := fun k z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
      (g := logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
      (z₀ := (0 : ℂ)) (r := r) (n := n)
      hrpos han_partial han_limit hunif
  have h_partial_coeff :
      ∀ k,
        (deriv^[n] (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)) 0 / n.factorial
          =
        ∑ i ∈ T k, liPairedSummand n i.1 := by
    intro k
    have hEqOn :
        Set.EqOn
            (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
            (fun z => ∑ i ∈ T k, logDeriv (fac i) z) K := by
      intro z hz
      simpa [term] using (h_partial_eq k hz)
    have hsopen : IsOpen K := Metric.isOpen_ball
    have hEqIter : iteratedDeriv n (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z) 0
        = iteratedDeriv n (fun z => ∑ i ∈ T k, logDeriv (fac i) z) 0 := by
      have hEqOn' :=
        Set.EqOn.iteratedDeriv_of_isOpen
          (f := fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)
          (g := fun z => ∑ i ∈ T k, logDeriv (fac i) z)
          (s := K) hEqOn hsopen n
      exact hEqOn' h0K
    have hEqIter' :
        (deriv^[n] (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)) 0
          =
        (deriv^[n] (fun z => ∑ i ∈ T k, logDeriv (fac i) z)) 0 := by
      simpa [iteratedDeriv_eq_iterate] using hEqIter
    have hsum_iter :
        (deriv^[n] (fun z => ∑ i ∈ T k, logDeriv (fac i) z)) 0
          =
        ∑ i ∈ T k, (deriv^[n] (fun z => logDeriv (fac i) z)) 0 := by
      have hsum_iter' :
          iteratedDeriv n (fun z => ∑ i ∈ T k, logDeriv (fac i) z) 0
            =
          ∑ i ∈ T k, iteratedDeriv n (fun z => logDeriv (fac i) z) 0 := by
        classical
        have hterm_contDiff :
            ∀ i ∈ T k, ContDiffAt ℂ n (fun z => logDeriv (fac i) z) 0 := by
          intro i hi
          have hA : AnalyticAt ℂ (fun z => logDeriv (fac i) z) 0 := by
            have hfac_diff : DifferentiableOn ℂ (fac i) K :=
              xiPairedLinearFactor_phi_differentiableOn_ball (r := r) hr_lt_one i.1
            have hfac_an : AnalyticAt ℂ (fac i) 0 :=
              (hfac_diff.analyticOnNhd Metric.isOpen_ball 0 h0K)
            have hfac_ne : fac i 0 ≠ 0 := by
              have hz1 : (0 : ℂ) ≠ (1 : ℂ) := by norm_num
              have hzavoid : ∀ ρ : NontrivialZero, (0 : ℂ) ≠ 1 - 1 / (ρ.val : ℂ) := by
                intro ρ h0eq
                have : (ρ.val : ℂ) = 1 := by
                  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
                  have h : (1 : ℂ) = (1 : ℂ) / ρ.val := sub_eq_zero.mp h0eq.symm
                  have : (ρ.val : ℂ) = (1 : ℂ) := by
                    have : (1 : ℂ) * ρ.val = (1 : ℂ) := (eq_div_iff hρ0).1 h
                    simpa using this
                  simpa using this
                exact (NontrivialZero.ne_one ρ) this
              exact xiPairedLinearFactor_phi_ne_zero_of_separation (z := (0 : ℂ)) hz1 hzavoid i.1
            unfold logDeriv
            apply AnalyticAt.fun_div
            · exact hfac_an.deriv
            · exact hfac_an
            · exact hfac_ne
          simpa [ContDiffAt] using hA.contDiffAt
        simpa using
          (iteratedDeriv_finset_sum (T := T k) (f := fun i z => logDeriv (fac i) z) (n := n)
            hterm_contDiff)
      simpa [iteratedDeriv_eq_iterate] using hsum_iter'
    have hterm_coeff :
        ∀ i : XiZeroWithMultiplicity,
          (deriv^[n] (fun z => logDeriv (fac i) z)) 0 / n.factorial = liPairedSummand n i.1 := by
      intro i
      have h' :
          (deriv^[n] (logDeriv (phi (xiPairedLinearFactor i.1)))) 0 / n.factorial
            = liPairedSummand n i.1 := by
        simpa [taylorCoeff] using (taylorCoeff_xiPairedLinearFactor (ρ := i.1) (n := n))
      have hphi_fac : phi (xiPairedLinearFactor i.1) = fac i := by
        funext z
        rfl
      simpa [hphi_fac] using h'
    calc
      (deriv^[n] (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)) 0 / n.factorial
          = (deriv^[n] (fun z => ∑ i ∈ T k, logDeriv (fac i) z)) 0 / n.factorial := by
              simp [hEqIter']
      _ = ∑ i ∈ T k, (deriv^[n] (fun z => logDeriv (fac i) z)) 0 / n.factorial := by
            simp [hsum_iter, Finset.sum_div]
      _ = ∑ i ∈ T k, liPairedSummand n i.1 := by
            classical
            simp [hterm_coeff]
  have hsum_sigma : Summable (fun i : XiZeroWithMultiplicity => liPairedSummand n i.1) :=
    summable_Li_paired_summand_withMultiplicity_of_genus_one hsigma_genus n
  have hright :
      Filter.Tendsto (fun k => ∑ i ∈ T k, liPairedSummand n i.1) atTop
        (𝓝 (∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1)) := by
    have h_hassum :
        HasSum (fun i : XiZeroWithMultiplicity => liPairedSummand n i.1)
          (∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1) :=
      Summable.hasSum hsum_sigma
    exact h_hassum.comp hT_atTop
  have hleft' :
      Filter.Tendsto (fun k => ∑ i ∈ T k, liPairedSummand n i.1) atTop
        (𝓝 (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n)) := by
    have hcoeff' :
        Filter.Tendsto
            (fun k =>
              (deriv^[n] (fun z => logDeriv (fun w => ∏ i ∈ T k, fac i w) z)) 0 / n.factorial)
            atTop
            (𝓝 (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n)) := by
      simpa [taylorCoeff] using hcoeff
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall h_partial_coeff) hcoeff'
  have h_xi_sq :
      taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n
        = ∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1 :=
    tendsto_nhds_unique hleft' hright
  have hweighted :
      (∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1)
        =
      ∑' ρ : NontrivialZero,
        (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ :=
    tsum_Li_paired_summand_withMultiplicity_eq_weighted_tsum n hsum_sigma
  have hsq := taylorCoeff_xi_sq (n := n)
  calc
    taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n) := by
            have h' :
                (2 : ℂ) * taylorCoeff riemannXi n
                  = taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n := by
              simpa [mul_comm] using hsq.symm
            calc
              taylorCoeff riemannXi n
                  = (2⁻¹ : ℂ) * ((2 : ℂ) * taylorCoeff riemannXi n) := by
                simp
              _ = (2⁻¹ : ℂ) * taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n := by
                simp [h']
    _ = (2⁻¹ : ℂ) * ∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1 := by
          simp [h_xi_sq]
    _ = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by
          rw [hweighted]
end LiCriterion

-- Prove2me | solution 1 for LiCriterion.paired_sum_formula_of_mtest_and_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:01:33.497369+00:00
-- url     : https://prove2.me/submissions/8d7dc456-6e27-412d-a21f-2e4d1cd2d9e9

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_54.hex_57.Thm_LiCriterion_deriv_iterate_tendsto_of_uniform
import Theorems.hex_23.hex_0c.Thm_LiCriterion_deriv_one_div_one_sub
import Theorems.hex_52.hex_97.Thm_LiCriterion_deriv_xiPairedFactor
import Theorems.hex_b8.hex_bd.Thm_LiCriterion_eventually_le_norm_of_summable_inv_norm_sq
import Theorems.hex_26.hex_e3.Thm_LiCriterion_exists_increasing_finite_cover_zeros
import Theorems.hex_8b.hex_5f.Thm_LiCriterion_inv_norm_sub_half_sq_le
import Theorems.hex_75.hex_dd.Thm_LiCriterion_iteratedDeriv_finset_sum
import Theorems.hex_5a.hex_6b.Thm_LiCriterion_logDeriv_eq_rootLogDeriv
import Theorems.hex_7c.hex_dd.Thm_LiCriterion_phi_analytic
import Theorems.hex_8a.hex_ad.Thm_LiCriterion_summable_Li_paired_summand_of_genus_one
import Theorems.hex_a0.hex_2f.Thm_LiCriterion_taylorCoeff_xiPairedFactor
import Theorems.hex_f8.hex_85.Thm_LiCriterion_taylorCoeff_xi_sq
import Theorems.hex_89.hex_42.Thm_LiCriterion_xiPairedFactor_differentiable
import Theorems.hex_a3.hex_29.Thm_LiCriterion_xiPairedFactor_phi_differentiableOn_ball
import Theorems.hex_3f.hex_6b.Thm_LiCriterion_xiPairedFactor_phi_multipliableLocallyUniformlyOn_ball_of_genus_one
import Theorems.hex_80.hex_80.Thm_LiCriterion_xiPairedFactor_phi_ne_zero_of_separation
import Theorems.hex_3b.hex_35.Thm_LiCriterion_xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm_on_ball
import Theorems.hex_5c.hex_0b.Thm_LiCriterion_xiPairedFactor_phi_tprod_ne_zero_of_separation_of_genus_one
import Theorems.hex_3e.hex_3e.Thm_LiCriterion_xi_nonzero_away_from_nontrivial_zeros
import Theorems.hex_e7.hex_9a.Thm_LiCriterion_xi_sq_factorization_paired_of_genus_one
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hsep : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      (z ≠ 1) ∧ (∀ ρ : NontrivialZero, z ≠ 1 - 1 / ρ.val))
    (_hpair : ∀ ρ : NontrivialZero, ∃ ρ' : NontrivialZero, ρ'.val = 1 - ρ.val)
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ := by
  intro n
  classical
  -- Provide the shifted-product factorization as a typeclass instance for derived lemmas.
  have hhad' : xi_factorization_shifted_prod := by
    simpa [xi_factorization_shifted_prod] using hhad
  let : Fact xi_factorization_shifted_prod := ⟨hhad'⟩
  -- Choose an increasing exhaustion of the zero set by finite subsets.
  obtain ⟨T, monoT, coverT⟩ := exists_increasing_finite_cover_zeros
  -- Choose a separation radius (inside the unit disk) to avoid all points `1 - 1/ρ`.
  obtain ⟨r, hrpos, hr_lt_one, havoid⟩ := hsep
  let K : Set ℂ := Metric.ball (0 : ℂ) r
  have h0K : (0 : ℂ) ∈ K := Metric.mem_ball_self hrpos
  -- The pulled-back paired factor and its logarithmic derivative.
  let fac : NontrivialZero → ℂ → ℂ := fun ρ z => xiPairedFactor ρ (1 / (1 - z))
  let term : NontrivialZero → ℂ → ℂ := fun ρ z => logDeriv (fac ρ) z
  -- A summable majorant for the M-test bounds on `logDeriv (fac ρ)`.
  let A : ℝ := (1 : ℝ) / (1 - r) + (1 / 2 : ℝ)
  let Cfac : ℝ := 4 * A ^ 2
  let C : ℝ := 16 * A * ((1 : ℝ) / (1 - r)) ^ 2
  let u : NontrivialZero → ℝ := fun ρ => C * ((1 : ℝ) / ‖ρ.val‖ ^ 2)
  have hu : Summable u := by
    simpa [u] using (hgenus.mul_left C)
  -- Eventual bound `‖ρ‖ ≥ 1` from genus-1 summability.
  have hlarge :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, (1 : ℝ) ≤ ‖ρ.val‖ :=
    eventually_le_norm_of_summable_inv_norm_sq hgenus (R := 1) (by norm_num)
  -- Eventual smallness of the crude `O(1/‖ρ‖²)` bound on `‖fac ρ z - 1‖`,
  -- used to control the denominator in `logDeriv`.
  have hsmallCfac :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite,
        Cfac * ((1 : ℝ) / ‖ρ.val‖ ^ 2) ≤ (1 / 2 : ℝ) := by
    have ht :
        Filter.Tendsto (fun ρ : NontrivialZero => Cfac * ((1 : ℝ) / ‖ρ.val‖ ^ 2))
          Filter.cofinite (𝓝 (0 : ℝ)) :=
      (hgenus.mul_left Cfac).tendsto_cofinite_zero
    exact ht.eventually_le_const (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
  -- Cofinite uniform bound on the logarithmic derivative (for the uniform M-test).
  have hbound :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, ∀ z ∈ K, ‖term ρ z‖ ≤ u ρ := by
    filter_upwards [hlarge, hsmallCfac] with ρ hρlarge hρsmall z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    -- `‖(1/(1-z))‖` is uniformly bounded on the ball by `1/(1-r)`.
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
    have hA : ‖(1 : ℂ) / ((1 : ℂ) - z) - (1 / 2 : ℂ)‖ ≤ A := by
      have htri :
          ‖(1 : ℂ) / ((1 : ℂ) - z) - (1 / 2 : ℂ)‖ ≤
            ‖(1 : ℂ) / ((1 : ℂ) - z)‖ + ‖(1 / 2 : ℂ)‖ := by
        simpa [sub_eq_add_neg] using
          (norm_add_le ((1 : ℂ) / ((1 : ℂ) - z)) (-(1 / 2 : ℂ)))
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      dsimp [A]
      nlinarith [htri, h_inv_bound, hhalf]
    have h_inv_sq : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ ≤ ((1 : ℝ) / (1 - r)) ^ 2 := by
      have : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ = ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ^ 2 := by
        -- `‖w^2‖ = ‖w‖^2`
        simp [pow_two]
      rw [this]
      have hnonneg : 0 ≤ ‖(1 : ℂ) / ((1 : ℂ) - z)‖ := by positivity
      have hnonneg' : 0 ≤ (1 : ℝ) / (1 - r) := by
        have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        exact div_nonneg (by norm_num) hpos.le
      -- square the bound `h_inv_bound`
      simpa [pow_two] using mul_le_mul h_inv_bound h_inv_bound hnonneg hnonneg'
    -- Control the denominator `‖fac ρ z‖` away from `0`
    -- using the crude `O(1/‖ρ‖²)` bound.
    have hfac_sub :
        ‖fac ρ z - (1 : ℂ)‖ ≤ Cfac * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
      have hz' : z ∈ Metric.ball (0 : ℂ) r := hz
      have h :=
        xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm_on_ball (r := r) hr_lt_one
          (ρ := ρ) hρlarge z hz'
      simpa [fac, Cfac, A] using h
    have hfac_sub' : ‖fac ρ z - (1 : ℂ)‖ ≤ (1 / 2 : ℝ) := le_trans hfac_sub hρsmall
    have hfac_norm : (1 / 2 : ℝ) ≤ ‖fac ρ z‖ := by
      -- `‖fac‖ ≥ 1 - ‖fac - 1‖ ≥ 1/2`
      have htri : (1 : ℝ) - ‖fac ρ z‖ ≤ ‖(1 : ℂ) - fac ρ z‖ := by
        simpa [norm_one] using (norm_sub_norm_le (1 : ℂ) (fac ρ z))
      have htri' : (1 : ℝ) - ‖fac ρ z‖ ≤ ‖fac ρ z - (1 : ℂ)‖ := by
        simpa [norm_sub_rev] using htri
      have : (1 : ℝ) - ‖fac ρ z‖ ≤ (1 / 2 : ℝ) := le_trans htri' hfac_sub'
      linarith
    -- Bound the derivative of `fac ρ` by chain rule and crude norm estimates.
    have hdf :
        deriv (fac ρ) z =
          deriv (xiPairedFactor ρ) ((1 : ℂ) / ((1 : ℂ) - z)) *
            deriv (fun w : ℂ => (1 : ℂ) / ((1 : ℂ) - w)) z := by
      have h_outer : DifferentiableAt ℂ (xiPairedFactor ρ) ((1 : ℂ) / ((1 : ℂ) - z)) :=
        (xiPairedFactor_differentiable ρ).differentiableAt
      have h_inner : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / ((1 : ℂ) - w)) z := by
        apply DifferentiableAt.div
        · exact differentiableAt_const (c := (1 : ℂ))
        · exact
            (DifferentiableAt.sub
              (differentiableAt_const (c := (1 : ℂ))) differentiableAt_id)
        · exact hzsub
      -- `deriv_comp` is the chain rule.
      simpa [fac, Function.comp_def] using (deriv_comp z h_outer h_inner)
    have hderiv_inner :
        deriv (fun w : ℂ => (1 : ℂ) / ((1 : ℂ) - w)) z
          = (1 : ℂ) / ((1 : ℂ) - z) ^ 2 := by
      simpa [one_div] using (deriv_one_div_one_sub (z := z) hzsub)
    have hderiv_outer :
        deriv (xiPairedFactor ρ) ((1 : ℂ) / ((1 : ℂ) - z)) =
          -(2 : ℂ) *
            ((((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2)) := by
      simpa using (deriv_xiPairedFactor ρ ((1 : ℂ) / ((1 : ℂ) - z)))
    have hderiv_bound :
        ‖deriv (fac ρ) z‖ ≤
          (8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
      -- combine the explicit derivative formulas and the `‖ρ-1/2‖` estimate
      have hρhalf_le :
          (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2
            ≤ (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) :=
        inv_norm_sub_half_sq_le (ρ := ρ) hρlarge
      -- rewrite `‖((ρ - 1/2)^2)‖ = ‖ρ-1/2‖^2`
      have hρhalf' :
          ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖ = ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
        simp [pow_two]
      -- `‖deriv fac‖ = ‖deriv outer * deriv inner‖`
      rw [hdf, hderiv_outer, hderiv_inner]
      -- bound by product of norms
      have := (norm_mul
        (-(2 : ℂ) * ((((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2)))
        ((1 : ℂ) / ((1 : ℂ) - z) ^ 2))
      -- use `norm_mul` + crude bounds
      calc
        ‖(-(2 : ℂ) *
              ((((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) /
                ((ρ.val - (1 / 2 : ℂ)) ^ 2))) *
            ((1 : ℂ) / ((1 : ℂ) - z) ^ 2)‖
            =
              ‖-(2 : ℂ) *
                  ((((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) /
                    ((ρ.val - (1 / 2 : ℂ)) ^ 2))‖ *
                ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ := by
          simp
        _ ≤ (2 : ℝ) *
              (‖((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)‖ / ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖) *
              ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖ := by
                -- `‖-2 * x‖ = 2 * ‖x‖` and `‖a/b‖ = ‖a‖/‖b‖`
                have :
                    ‖-(2 : ℂ) *
                        ((((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) /
                          ((ρ.val - (1 / 2 : ℂ)) ^ 2))‖
                      =
                        (2 : ℝ) *
                          ‖(((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)) /
                            ((ρ.val - (1 / 2 : ℂ)) ^ 2)‖ := by
                  simp
                rw [this]
                gcongr
                simp
        _ ≤ (2 : ℝ) *
              (A * ((4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2))) *
              ((1 : ℝ) / (1 - r)) ^ 2 := by
                -- Use `h_inv_sq`, `hA`, and the `‖ρ-1/2‖` reciprocal bound.
                have hden_ne : ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖ ≠ 0 := by
                  have : ((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2 ≠ 0 := by
                    apply pow_ne_zero 2
                    have hρne : (ρ.val : ℂ) ≠ (1 / 2 : ℂ) := by
                      intro hEq
                      have hnorm : (‖ρ.val‖ : ℝ) = (1 / 2 : ℝ) := by
                        simp [hEq]
                      have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [hnorm] using hρlarge
                      nlinarith
                    exact sub_ne_zero.mpr hρne
                  exact norm_ne_zero_iff.2 this
                have hdiv :
                    ‖((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)‖ /
                        ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖
                      =
                        ‖((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)‖ *
                          ((1 : ℝ) / ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖) := by
                  simp [div_eq_mul_inv]
                rw [hdiv]
                have hρhalf'' :
                    (1 : ℝ) / ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖
                      = (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
                  rw [hρhalf']
                -- Use the bounds (reassociate to apply `mul_le_mul_of_nonneg_left` cleanly).
                have h_inner :
                    (‖((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)‖ *
                        ((1 : ℝ) / ‖((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2‖)) *
                          ‖(1 : ℂ) / ((1 : ℂ) - z) ^ 2‖
                      ≤
                        (A * ((4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2))) *
                          ((1 : ℝ) / (1 - r)) ^ 2 := by
                  have hA0 : 0 ≤ A :=
                    le_trans
                      (by positivity :
                        (0 : ℝ) ≤ ‖((1 : ℂ) / ((1 : ℂ) - z)) - (1 / 2 : ℂ)‖)
                      hA
                  have hb0 : 0 ≤ A * ((4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) :=
                    mul_nonneg hA0 (by positivity)
                  refine mul_le_mul ?_ h_inv_sq (by positivity) hb0
                  · refine mul_le_mul hA ?_ (by positivity) hA0
                    -- `1/‖ρ-1/2‖² ≤ 4/‖ρ‖²`
                    simpa [hρhalf''] using hρhalf_le
                simpa [mul_assoc] using
                  (mul_le_mul_of_nonneg_left h_inner (by positivity : (0 : ℝ) ≤ (2 : ℝ)))
        _ = (8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
              ring
    -- Finally bound `logDeriv (fac ρ)` using `‖fac‖ ≥ 1/2`.
    have hinv_fac : ‖(fac ρ z)⁻¹‖ ≤ (2 : ℝ) := by
      have hpos_half : 0 < (1 / 2 : ℝ) := by norm_num
      have h := one_div_le_one_div_of_le hpos_half hfac_norm
      -- `‖x⁻¹‖ = 1/‖x‖`
      simpa [one_div] using (show (1 : ℝ) / ‖fac ρ z‖ ≤ (2 : ℝ) from by
        simpa using h)
    -- `‖logDeriv (fac ρ) z‖ = ‖deriv (fac ρ) z / fac ρ z‖ ≤ ‖deriv‖ * ‖(fac)⁻¹‖`
    have : ‖term ρ z‖ ≤ u ρ := by
      unfold term logDeriv
      have hmul :
          ‖deriv (fac ρ) z / fac ρ z‖ = ‖deriv (fac ρ) z‖ * ‖(fac ρ z)⁻¹‖ := by
        simp [div_eq_mul_inv]
      have hA_nonneg : 0 ≤ A := by
        dsimp [A]
        have hr' : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        have hdiv_nonneg : 0 ≤ (1 : ℝ) / ((1 : ℝ) - r) :=
          div_nonneg (by norm_num) hr'.le
        exact add_nonneg hdiv_nonneg (by norm_num)
      have hbound_nonneg :
          0 ≤ (8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
        have h8 : 0 ≤ (8 : ℝ) := by norm_num
        have hsq : 0 ≤ ((1 : ℝ) / (1 - r)) ^ 2 := by positivity
        have hρ : 0 ≤ (1 : ℝ) / ‖ρ.val‖ ^ 2 := by positivity
        have h1 : 0 ≤ (8 : ℝ) * A := mul_nonneg h8 hA_nonneg
        have h2 : 0 ≤ (8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 := mul_nonneg h1 hsq
        have h3 :
            0 ≤ (8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2) :=
          mul_nonneg h2 hρ
        simpa [mul_assoc] using h3
      have hprod :
          ‖deriv (fac ρ) z‖ * ‖(fac ρ z)⁻¹‖ ≤
            ((8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) * (2 : ℝ) :=
        mul_le_mul hderiv_bound hinv_fac (by positivity) hbound_nonneg
      calc
        ‖deriv (fac ρ) z / fac ρ z‖
            = ‖deriv (fac ρ) z‖ * ‖(fac ρ z)⁻¹‖ := hmul
        _ ≤ ((8 : ℝ) * A * ((1 : ℝ) / (1 - r)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) * (2 : ℝ) := hprod
        _ = u ρ := by
              simp [u, C]
              ring
    simpa using this
  -- Uniform convergence of the partial sums of `term` to the `tsum` on the ball.
  have hsum_unif :
      TendstoUniformlyOn
        (fun t : Finset NontrivialZero => fun z => ∑ ρ ∈ t, term ρ z)
        (fun z => ∑' ρ : NontrivialZero, term ρ z)
        atTop K :=
    tendstoUniformlyOn_tsum_of_cofinite_eventually hu hbound
  -- Restrict uniform convergence to the chosen exhaustion `T`.
  have hT_atTop : Filter.Tendsto T atTop (atTop : Filter (Finset NontrivialZero)) := by
    apply Monotone.tendsto_atTop_finset monoT
    intro ρ
    have : ρ ∈ (⋃ n, (T n : Set NontrivialZero)) := by
      simp [coverT]
    simpa [Set.mem_iUnion] using this
  have hsum_unif_T :
      TendstoUniformlyOn
        (fun k : ℕ => fun z => ∑ ρ ∈ T k, term ρ z)
        (fun z => ∑' ρ : NontrivialZero, term ρ z)
        atTop K :=
    hsum_unif.seq_tendstoUniformlyOn T hT_atTop
  -- Identify each partial log-derivative with the corresponding finite sum.
  have h_partial_eq : ∀ k, Set.EqOn
      (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
      (fun z => ∑ ρ ∈ T k, term ρ z) K := by
    intro k z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
    have hfac_ne : ∀ ρ ∈ T k, fac ρ z ≠ 0 := by
      intro ρ hρ
      exact xiPairedFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid ρ
    have hfac_diff : ∀ ρ ∈ T k, DifferentiableAt ℂ (fac ρ) z := by
      intro ρ hρ
      have hWithin : DifferentiableWithinAt ℂ (fac ρ) K z :=
        (xiPairedFactor_phi_differentiableOn_ball (r := r) hr_lt_one ρ) z hz
      exact hWithin.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    -- Use the (mathlib) finite-product log-derivative identity.
    simpa [term, fac, logDeriv_eq_rootLogDeriv] using
      (_root_.logDeriv_prod (s := T k) (f := fac) (x := z) hfac_ne hfac_diff)
  -- The ξ² factorization identifies the limit log-derivative with the `tsum` of `term`.
  have h_limit_eq : Set.EqOn
      (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
      (fun z => ∑' ρ : NontrivialZero, term ρ z) K := by
    intro z hz
    have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
    have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
    have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    -- Factor ξ² via the paired quadratic product.
    obtain ⟨a₂, hξ₂⟩ := xi_sq_factorization_paired_of_genus_one hgenus hhad
    have hφ :
        (fun w => (riemannXi (1 / (1 - w))) ^ 2)
          = fun w => Complex.exp a₂ * ∏' ρ : NontrivialZero, fac ρ w := by
      funext w
      simpa [fac] using (hξ₂ (1 / (1 - w)))
    -- Drop the constant prefactor.
    have h_drop :
        logDeriv (fun w => Complex.exp a₂ * (∏' ρ : NontrivialZero, fac ρ w)) z
          = logDeriv (fun w => ∏' ρ : NontrivialZero, fac ρ w) z := by
      -- Translate the mathlib lemma to our local `logDeriv` definition.
      simpa [logDeriv, _root_.logDeriv, _root_.logDeriv_apply] using
        (_root_.logDeriv_const_mul (x := z) (a := Complex.exp a₂)
          (f := fun w => ∏' ρ : NontrivialZero, fac ρ w) (ha := Complex.exp_ne_zero a₂))
    -- Summability of the log-derivative terms at this `z` from the cofinite M-test bound.
    have hm : Summable (fun ρ : NontrivialZero => logDeriv (fac ρ) z) := by
      have hbound_z :
          ∀ᶠ ρ : NontrivialZero in Filter.cofinite, ‖term ρ z‖ ≤ u ρ := by
        filter_upwards [hbound] with ρ hρ using hρ z hz
      exact Summable.of_norm_bounded_eventually hu hbound_z
    have hf_ne : ∀ ρ : NontrivialZero, fac ρ z ≠ 0 :=
      fun ρ => xiPairedFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid ρ
    have hd : ∀ ρ : NontrivialZero, DifferentiableOn ℂ (fac ρ) K := fun ρ =>
      xiPairedFactor_phi_differentiableOn_ball (r := r) hr_lt_one ρ
    have htend : MultipliableLocallyUniformlyOn fac K :=
      xiPairedFactor_phi_multipliableLocallyUniformlyOn_ball_of_genus_one
        (r := r) hr_lt_one hgenus
    have hnez : (∏' ρ : NontrivialZero, fac ρ z) ≠ 0 :=
      xiPairedFactor_phi_tprod_ne_zero_of_separation_of_genus_one
        (r := r) hr_lt_one hgenus (z := z) hz
        hzavoid
    have h_log :
        logDeriv (fun w => ∏' ρ : NontrivialZero, fac ρ w) z
          = ∑' ρ : NontrivialZero, logDeriv (fac ρ) z := by
      -- Apply `logDeriv_tprod_eq_tsum` pointwise at `z`.
      let s : Set ℂ := K
      have hs : IsOpen s := Metric.isOpen_ball
      simpa [s, logDeriv_eq_rootLogDeriv] using
        (logDeriv_tprod_eq_tsum (ι := NontrivialZero) (s := s) hs (x := z) (hx := hz)
          (f := fac)
          (hf := fun ρ => hf_ne ρ)
          (hd := fun ρ => hd ρ)
          (hm := by simpa [term, logDeriv_eq_rootLogDeriv] using hm)
          (htend := htend) (hnez := hnez))
    -- Combine everything.
    calc
      logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)) z
          = logDeriv (fun w => Complex.exp a₂ * (∏' ρ : NontrivialZero, fac ρ w)) z := by
              have hphi_def :
                  phi (fun s : ℂ => (riemannXi s) ^ 2) =
                    fun w => (riemannXi (1 / (1 - w))) ^ 2 := by
                funext w
                rfl
              calc
                logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)) z
                    = logDeriv (fun w => (riemannXi (1 / (1 - w))) ^ 2) z := by
                        simp [hphi_def]
                _ = logDeriv (fun w => Complex.exp a₂ * (∏' ρ : NontrivialZero, fac ρ w)) z := by
                        have := congrArg (fun F : ℂ → ℂ => logDeriv F z) hφ
                        simpa [one_div] using this
      _ = logDeriv (fun w => ∏' ρ : NontrivialZero, fac ρ w) z := h_drop
      _ = ∑' ρ : NontrivialZero, term ρ z := by
            simpa [term] using h_log
  -- Uniform convergence of the partial log-derivatives to the ξ² log-derivative.
  have hunif :
      TendstoUniformlyOn
        (fun k z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
        (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
        atTop K := by
    have hunif_term :
        TendstoUniformlyOn (fun k : ℕ => fun z => ∑ ρ ∈ T k, term ρ z)
          (fun z => ∑' ρ : NontrivialZero, term ρ z) atTop K := hsum_unif_T
    have hunif' :
        TendstoUniformlyOn (fun k z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
          (fun z => ∑' ρ : NontrivialZero, term ρ z) atTop K := by
      refine hunif_term.congr (Filter.Eventually.of_forall ?_)
      intro k
      exact (h_partial_eq k).symm
    exact hunif'.congr_right h_limit_eq.symm
  -- Analyticity of the partial and limiting log-derivatives on the ball.
  have han_limit :
      AnalyticOnNhd ℂ (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2))) K := by
    intro z hz
    have hz' : ‖z‖ < 1 := by
      have : ‖z‖ < r := by
        -- unfold `K = ball 0 r`
        simpa [K, Metric.mem_ball, dist_eq_norm] using hz
      exact lt_of_lt_of_le this hr_lt_one.le
    have hf_entire : Differentiable ℂ (fun s : ℂ => (riemannXi s) ^ 2) := xi_entire.pow 2
    have hphi_an : AnalyticAt ℂ (phi (fun s : ℂ => (riemannXi s) ^ 2)) z :=
      phi_analytic hf_entire hz'
    have hphi_ne : phi (fun s : ℂ => (riemannXi s) ^ 2) z ≠ 0 := by
      -- If `riemannXi (1/(1-z)) = 0` then `1/(1-z)` equals a nontrivial zero, hence
      -- `z = 1 - 1/ρ`, contradicting separation.
      have hneq : ∀ ρ : NontrivialZero, (1 / (1 - z) : ℂ) ≠ ρ.val := by
        intro ρ hEq
        have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
        have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
        have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
        have : z = 1 - 1 / (ρ.val : ℂ) := by
          -- Solve `1/(1-z) = ρ` for `z`.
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
      -- `phi f z = (riemannXi (1/(1-z)))^2`.
      simpa [phi] using pow_ne_zero 2 hxi_ne
    -- `logDeriv` is analytic as a quotient of analytic functions, away from zeros.
    have : AnalyticAt ℂ (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2))) z := by
      unfold logDeriv
      apply AnalyticAt.fun_div
      · exact hphi_an.deriv
      · exact hphi_an
      · exact hphi_ne
    exact this
  have han_partial :
      ∀ k, AnalyticOnNhd ℂ (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z) K := by
    intro k z hz
    -- The finite product is complex differentiable on the ball.
    have hprod_diff :
        DifferentiableOn ℂ (fun w : ℂ => ∏ ρ ∈ T k, fac ρ w) K := by
      refine DifferentiableOn.fun_finsetProd (u := T k) ?_
      intro ρ hρ
      exact xiPairedFactor_phi_differentiableOn_ball (r := r) hr_lt_one ρ
    have hprod_an : AnalyticAt ℂ (fun w : ℂ => ∏ ρ ∈ T k, fac ρ w) z :=
      (hprod_diff.analyticOnNhd Metric.isOpen_ball z hz)
    have hprod_ne : (∏ ρ ∈ T k, fac ρ z) ≠ 0 := by
      have hz1 : z ≠ (1 : ℂ) := (havoid z hz).1
      have hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ) := (havoid z hz).2
      refine Finset.prod_ne_zero_iff.2 ?_
      intro ρ hρ
      exact xiPairedFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid ρ
    -- `logDeriv` is analytic as a quotient of analytic functions.
    unfold logDeriv
    apply AnalyticAt.fun_div
    · exact hprod_an.deriv
    · exact hprod_an
    · exact hprod_ne
  -- Apply Weierstrass (uniform convergence ⇒ convergence of Taylor coefficients).
  have hcoeff :
      Filter.Tendsto
          (fun k => (deriv^[n] (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)) 0 / n.factorial)
          atTop
          (𝓝 ((deriv^[n] (logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))) 0 / n.factorial)) :=
    deriv_iterate_tendsto_of_uniform
      (f := fun k z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
      (g := logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2)))
      (z₀ := (0 : ℂ)) (r := r) (n := n)
      hrpos han_partial han_limit hunif
  -- Identify the coefficient limits with `taylorCoeff` and rewrite the partial coefficients.
  have h_partial_coeff :
      ∀ k,
        (deriv^[n] (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)) 0 / n.factorial
          =
        ∑ ρ ∈ T k, liPairedSummand n ρ := by
    intro k
    -- On the ball, `logDeriv` of the product equals the finite sum of `logDeriv`s.
    have hEqOn :
        Set.EqOn
            (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
            (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z) K := by
      intro z hz
      simpa [term] using (h_partial_eq k hz)
    have hsopen : IsOpen K := Metric.isOpen_ball
    have hEqIter : iteratedDeriv n (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z) 0
        = iteratedDeriv n (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z) 0 := by
      have hEqOn' :=
        Set.EqOn.iteratedDeriv_of_isOpen
          (f := fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)
          (g := fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z)
          (s := K) hEqOn hsopen n
      exact hEqOn' h0K
    have hEqIter' :
        (deriv^[n] (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)) 0
          =
        (deriv^[n] (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z)) 0 := by
      simpa [iteratedDeriv_eq_iterate] using hEqIter
    -- The iterated derivative of the finite sum is the finite sum of iterated derivatives.
    have hsum_iter :
        (deriv^[n] (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z)) 0
          =
        ∑ ρ ∈ T k, (deriv^[n] (fun z => logDeriv (fac ρ) z)) 0 := by
      -- Use `iteratedDeriv_add` repeatedly via `Finset.induction_on`.
      have hsum_iter' :
          iteratedDeriv n (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z) 0
            =
          ∑ ρ ∈ T k, iteratedDeriv n (fun z => logDeriv (fac ρ) z) 0 := by
        classical
        -- Each summand is analytic on `K`, hence `C^n` at `0`.
        have hterm_contDiff :
            ∀ ρ ∈ T k, ContDiffAt ℂ n (fun z => logDeriv (fac ρ) z) 0 := by
          intro ρ hρ
          have hA : AnalyticAt ℂ (fun z => logDeriv (fac ρ) z) 0 := by
            -- `fac ρ` is differentiable on `K` and nonzero on `K`.
            have hfac_diff : DifferentiableOn ℂ (fac ρ) K :=
              xiPairedFactor_phi_differentiableOn_ball (r := r) hr_lt_one ρ
            have hfac_an : AnalyticAt ℂ (fac ρ) 0 :=
              (hfac_diff.analyticOnNhd Metric.isOpen_ball 0 h0K)
            have hfac_ne : fac ρ 0 ≠ 0 := by
              have hz1 : (0 : ℂ) ≠ (1 : ℂ) := by norm_num
              have hzavoid : ∀ ρ : NontrivialZero, (0 : ℂ) ≠ 1 - 1 / (ρ.val : ℂ) := by
                intro ρ h0eq
                -- `0 = 1 - 1/ρ` would force `ρ = 1`, impossible for nontrivial zeros.
                have : (ρ.val : ℂ) = 1 := by
                  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
                  have h : (1 : ℂ) = (1 : ℂ) / ρ.val := sub_eq_zero.mp h0eq.symm
                  have : (ρ.val : ℂ) = (1 : ℂ) := by
                    have : (1 : ℂ) * ρ.val = (1 : ℂ) := (eq_div_iff hρ0).1 h
                    simpa using this
                  simpa using this
                exact (NontrivialZero.ne_one ρ) this
              exact xiPairedFactor_phi_ne_zero_of_separation (z := (0 : ℂ)) hz1 hzavoid ρ
            unfold logDeriv
            apply AnalyticAt.fun_div
            · exact hfac_an.deriv
            · exact hfac_an
            · exact hfac_ne
          -- Analytic ⇒ smooth.
          simpa [ContDiffAt] using hA.contDiffAt
        -- Now distribute `iteratedDeriv` over the Finset sum.
        simpa using
          (iteratedDeriv_finset_sum
            (T := T k) (f := fun ρ z => logDeriv (fac ρ) z) (n := n) hterm_contDiff)
      -- Convert to `deriv^[n]`.
      simpa [iteratedDeriv_eq_iterate] using hsum_iter'
    -- Finish: rewrite each term with `taylorCoeff_xiPairedFactor`.
    have hterm_coeff :
        ∀ ρ, (deriv^[n] (fun z => logDeriv (fac ρ) z)) 0 / n.factorial = liPairedSummand n ρ := by
      intro ρ
      have h' :
          (deriv^[n] (logDeriv (phi (xiPairedFactor ρ)))) 0 / n.factorial =
            liPairedSummand n ρ := by
        simpa [taylorCoeff] using (taylorCoeff_xiPairedFactor (ρ := ρ) (n := n))
      have hphi_fac : phi (xiPairedFactor ρ) = fac ρ := by
        funext z
        rfl
      simpa [hphi_fac] using h'
    calc
      (deriv^[n] (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)) 0 / n.factorial
          = (deriv^[n] (fun z => ∑ ρ ∈ T k, logDeriv (fac ρ) z)) 0 / n.factorial := by
              simp [hEqIter']
      _ = ∑ ρ ∈ T k, (deriv^[n] (fun z => logDeriv (fac ρ) z)) 0 / n.factorial := by
            -- distribute division by `n!` and use `hsum_iter`
            simp [hsum_iter, Finset.sum_div]
      _ = ∑ ρ ∈ T k, liPairedSummand n ρ := by
            classical
            simp [hterm_coeff]
  -- The `tsum` limit of the finite sums over `T k`.
  have hsum_paired : Summable (fun ρ : NontrivialZero => liPairedSummand n ρ) :=
    summable_Li_paired_summand_of_genus_one hgenus n
  have hright :
      Filter.Tendsto (fun k => ∑ ρ ∈ T k, liPairedSummand n ρ) atTop
        (𝓝 (∑' ρ : NontrivialZero, liPairedSummand n ρ)) := by
    have h_hassum :
        HasSum (fun ρ : NontrivialZero => liPairedSummand n ρ)
          (∑' ρ : NontrivialZero, liPairedSummand n ρ) :=
      Summable.hasSum hsum_paired
    exact h_hassum.comp hT_atTop
  -- Conclude `taylorCoeff (ξ^2)` equals the paired `tsum` by uniqueness of limits.
  have hleft' :
      Filter.Tendsto (fun k => ∑ ρ ∈ T k, liPairedSummand n ρ) atTop
        (𝓝 (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n)) := by
    -- Rewrite the sequence using `h_partial_coeff` and identify the limit as `taylorCoeff`.
    have hcoeff' :
        Filter.Tendsto
            (fun k =>
              (deriv^[n] (fun z => logDeriv (fun w => ∏ ρ ∈ T k, fac ρ w) z)) 0 / n.factorial)
            atTop
            (𝓝 (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n)) := by
      -- `taylorCoeff` is definitional here.
      simpa [taylorCoeff] using hcoeff
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall h_partial_coeff) hcoeff'
  have h_xi_sq :
      taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n = ∑' ρ : NontrivialZero, liPairedSummand n ρ :=
    tendsto_nhds_unique hleft' hright
  -- Convert from ξ² back to ξ: `taylorCoeff (ξ^2) = 2 * taylorCoeff ξ`.
  have hsq := taylorCoeff_xi_sq (n := n)
  -- Solve for `taylorCoeff ξ`.
  calc
    taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * (taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n) := by
            -- multiply the identity `taylorCoeff (ξ^2) = 2 * taylorCoeff ξ` by `2⁻¹`
            have h' :
                (2 : ℂ) * taylorCoeff riemannXi n =
                  taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n := by
              simpa [mul_comm] using hsq.symm
            -- `a = 2⁻¹ * (2 * a)`
            calc
              taylorCoeff riemannXi n
                  = (2⁻¹ : ℂ) * ((2 : ℂ) * taylorCoeff riemannXi n) := by
                      simp
              _ = (2⁻¹ : ℂ) * taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n := by
                      simp [h']
    _ = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ := by
          simp [h_xi_sq]
end LiCriterion

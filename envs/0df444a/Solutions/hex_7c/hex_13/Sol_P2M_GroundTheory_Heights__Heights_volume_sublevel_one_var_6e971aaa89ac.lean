-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_volume_sublevel_one_var_6e971aaa89ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:56.180538+00:00
-- url     : https://prove2.me/submissions/9f6c6e31-1f3d-4728-95b4-232800857e85

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_db.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolySublevel
import Theorems.hex_dc.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (p : Polynomial ℂ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ha : η < ‖p.leadingCoeff‖ ^ 2) :
    volume {z : ℂ | ‖p.eval z‖ ≤ η} ≤
      ENNReal.ofReal (4 * Real.pi * p.natDegree * η ^ ((p.natDegree : ℝ)⁻¹)) := by
  classical
  have ha0 : 0 < ‖p.leadingCoeff‖ := by
    rcases (norm_nonneg p.leadingCoeff).eq_or_lt with h | h
    · rw [← h] at ha; nlinarith
    · exact h
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have hc : ∀ z, p.eval z = p.leadingCoeff := by
      intro z
      have h1 : p.leadingCoeff = p.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
      rw [h1]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      rw [Polynomial.eval_C]
    have hgt : η < ‖p.leadingCoeff‖ := by
      by_contra hle
      push Not at hle
      nlinarith
    have hempty : {z : ℂ | ‖p.eval z‖ ≤ η} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hc]
      exact hgt
    rw [hempty, measure_empty]
    exact bot_le
  set m := p.natDegree with hm
  set a := p.leadingCoeff with ha_def
  have hm0 : m ≠ 0 := hpos.ne'
  set ρ : ℝ := (η / ‖a‖) ^ ((m : ℝ)⁻¹) with hρ_def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (div_pos hη ha0) _
  have hρm : ρ ^ m = η / ‖a‖ := Real.rpow_inv_natCast_pow (div_pos hη ha0).le hm0
  have hroots : Multiset.card p.roots = m := IsAlgClosed.card_roots_eq_natDegree
  have hsub : {z : ℂ | ‖p.eval z‖ ≤ η} ⊆
      ⋃ r ∈ p.roots.toFinset, Metric.closedBall r (2 * ρ) := by
    intro z hz
    by_contra hcon
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Multiset.mem_toFinset, not_exists,
      not_le] at hcon
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
    have hlow := pow_card_le_norm_eval_prod_X_sub_C z (by positivity : (0 : ℝ) ≤ 2 * ρ) p.roots
      (fun r hr => by rw [← dist_eq_norm]; exact (hcon r hr).le)
    have heval : ‖p.eval z‖ =
        ‖a‖ * ‖(p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval z‖ := by
      conv_lhs => rw [← hfac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    rw [hroots, mul_pow] at hlow
    have hz' : ‖p.eval z‖ ≤ ‖a‖ * ρ ^ m := by
      rw [hρm, mul_div_cancel₀ _ ha0.ne']; exact hz
    have h2 : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two hm0
    have hρpos : 0 < ρ ^ m := pow_pos hρ0 m
    have h3 : ‖a‖ * (2 ^ m * ρ ^ m) ≤ ‖a‖ * ‖(p.roots.map fun r => Polynomial.X -
        Polynomial.C r).prod.eval z‖ := mul_le_mul_of_nonneg_left hlow ha0.le
    have h4 : ‖a‖ * ρ ^ m < ‖a‖ * (2 ^ m * ρ ^ m) := mul_lt_mul_of_pos_left (by nlinarith) ha0
    linarith
  have hρsq : ρ ^ 2 ≤ η ^ ((m : ℝ)⁻¹) := by
    have hη' : 0 ≤ η ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hη.le _
    rw [← pow_le_pow_iff_left₀ (by positivity) hη' hm0, ← pow_mul, mul_comm, pow_mul, hρm,
      Real.rpow_inv_natCast_pow hη.le hm0, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hcard : (p.roots.toFinset.card : ℝ) ≤ m := by
    exact_mod_cast hroots ▸ Multiset.toFinset_card_le p.roots
  calc volume {z : ℂ | ‖p.eval z‖ ≤ η}
      ≤ volume (⋃ r ∈ p.roots.toFinset, Metric.closedBall r (2 * ρ)) := measure_mono hsub
    _ ≤ ∑ r ∈ p.roots.toFinset, volume (Metric.closedBall r (2 * ρ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (4 * Real.pi * m * η ^ ((m : ℝ)⁻¹)) := by
        simp only [Complex.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_pos
        calc (p.roots.toFinset.card : ℝ) * ((2 * ρ) ^ 2 * Real.pi)
            = (p.roots.toFinset.card : ℝ) * (4 * Real.pi * ρ ^ 2) := by ring
          _ ≤ m * (4 * Real.pi * η ^ ((m : ℝ)⁻¹)) := by gcongr
          _ = 4 * Real.pi * m * η ^ ((m : ℝ)⁻¹) := by ring
end GroundTheory.Heights₂.Heights

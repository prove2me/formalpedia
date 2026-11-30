-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:18.321378+00:00
-- url     : https://prove2.me/submissions/926ee8da-9e48-4b79-abb3-e66920e7abbb

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral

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
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {A : Type*} [CommRing A] (p : Polynomial A) (hp : p.Monic)
    (f : A →+* ℂ) (z : ℂ) (hz : p.eval₂ f z = 0) (M : ℕ → ℝ)
    (hM : ∀ j < p.natDegree, ‖f (p.coeff j)‖ ≤ M j) :
    ‖z‖ ≤ max 1 (∑ j ∈ Finset.range p.natDegree, M j) := by
  set m := p.natDegree with hm_def
  by_contra hcon
  rw [not_le] at hcon
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hcon
  have hS : (∑ j ∈ Finset.range m, M j) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hcon
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hm_def, hp.coeff_natDegree, map_one,
    one_mul] at hz
  have hzm : z ^ m = -∑ j ∈ Finset.range m, f (p.coeff j) * z ^ j := by
    linear_combination hz
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, Finset.sum_range_zero, pow_zero, neg_zero] at hzm
    exact one_ne_zero hzm
  have hle : ‖z‖ ^ m ≤ (∑ j ∈ Finset.range m, M j) * ‖z‖ ^ (m - 1) := by
    calc ‖z‖ ^ m = ‖z ^ m‖ := (norm_pow _ _).symm
      _ = ‖∑ j ∈ Finset.range m, f (p.coeff j) * z ^ j‖ := by rw [hzm, norm_neg]
      _ ≤ ∑ j ∈ Finset.range m, ‖f (p.coeff j) * z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, M j * ‖z‖ ^ (m - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjm : j < m := Finset.mem_range.mp hj
          rw [norm_mul, norm_pow]
          have hj' : j ≤ m - 1 := by omega
          exact mul_le_mul (hM j hjm) (pow_le_pow_right₀ h1.le hj') (by positivity)
            ((norm_nonneg _).trans (hM j hjm))
      _ = _ := by rw [Finset.sum_mul]
  have hsplit : ‖z‖ ^ m = ‖z‖ * ‖z‖ ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have hpos : 0 < ‖z‖ ^ (m - 1) := by positivity
  have := le_of_mul_le_mul_right hle hpos
  linarith
end GroundTheory.Heights₂.Heights

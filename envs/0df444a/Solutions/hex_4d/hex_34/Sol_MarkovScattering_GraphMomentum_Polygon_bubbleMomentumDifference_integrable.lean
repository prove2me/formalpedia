-- Prove2me | solution 1 for MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_integrable
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:26:05.05588+00:00
-- url     : https://prove2.me/submissions/a81be020-5a84-48c7-87bf-96a68621f397

import Theorems.hex_3d.hex_96.Thm_MarkovScattering_GraphMomentum_Polygon_bubbleMomentumDifference_resolvent
import Definitions.hex_db.hex_1b.Def_MarkovScattering_MomentumSubtractedBubble

set_option autoImplicit false
open MeasureTheory MarkovScattering.GraphMomentum.Polygon
open scoped BigOperators
noncomputable section

private def lineConstant (m : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  2 + (1 + 2 * ‖p‖^2)/m^2

private theorem prop_bound {m : ℝ} (hm : 0 < m) (p k : Fin 4 → ℝ) :
    ordinaryBubblePropagator m (k+p) ≤ lineConstant m p * (1 + ‖k‖^2)⁻¹ := by
  let S := ∑ j : Fin 4, ((k+p) j)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcoord (j : Fin 4) : (k j)^2 ≤ 2 * S + 2 * ‖p‖^2 := by
    have hs : ((k+p) j)^2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg ((k+p) i)) (Finset.mem_univ j)
    have hp : |p j| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg p)).1 le_rfl j
    have hp' : (p j)^2 ≤ ‖p‖^2 := by
      rw [← sq_abs (p j)]
      gcongr
    simp only [Pi.add_apply] at hs
    nlinarith [sq_nonneg (k j + 2 * p j)]
  have hbound : 0 ≤ 2 * S + 2 * ‖p‖^2 := by positivity
  have hn : ‖k‖ ≤ Real.sqrt (2 * S + 2 * ‖p‖^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hbound]
    exact hcoord j
  have hn' : ‖k‖^2 ≤ 2 * S + 2 * ‖p‖^2 := by
    rw [← Real.sq_sqrt hbound]
    gcongr
  change (m^2+S)⁻¹ ≤ lineConstant m p * (1+‖k‖^2)⁻¹
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hc : 0 ≤ (1 + 2 * ‖p‖^2) / m^2 := by positivity
  have hmul : (1 + 2 * ‖p‖^2) / m^2 * m^2 = 1 + 2 * ‖p‖^2 :=
    div_mul_cancel₀ _ (by positivity)
  unfold lineConstant
  nlinarith [mul_nonneg hc hS, sq_nonneg m]

private theorem num_bound (p k : Fin 4 → ℝ) :
    |bubbleShiftNumerator p k| ≤ (8 * ‖p‖ + 4 * ‖p‖^2) * (1 + ‖k‖^2)^(1/2 : ℝ) := by
  have hk j : |k j| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg k)).1 le_rfl j
  have hp j : |p j| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg p)).1 le_rfl j
  let V := (1 + ‖k‖^2)^(1/2 : ℝ)
  have hVs : V = Real.sqrt (1 + ‖k‖^2) := (Real.sqrt_eq_rpow _).symm
  have hVk : ‖k‖ ≤ V := by
    rw [hVs, Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  have hV1 : 1 ≤ V := by
    rw [hVs, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖k‖]
  unfold bubbleShiftNumerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin 4, (2 * ‖p‖ + ‖p‖^2) * V := by
      apply Finset.sum_le_sum
      intro j _
      have hprod : 2 * |k j| * |p j| ≤ 2 * ‖p‖ * V := by
        rw [mul_right_comm 2 ‖p‖]
        gcongr
        · exact (hk j).trans hVk
        · exact hp j
      have hsq : (p j)^2 ≤ ‖p‖^2 * V := by
        rw [← sq_abs (p j)]
        calc
          _ ≤ ‖p‖^2 := by gcongr; exact hp j
          _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hV1
      calc
        _ ≤ |2 * k j * p j| + |(p j)^2| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (p j)), add_mul]
          exact add_le_add hprod hsq
    _ = _ := by simp [V]; ring

theorem solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Fin 4 → ℝ) : Integrable (bubbleMomentumDifference a b p) := by
  let C := (8 * ‖p‖ + 4 * ‖p‖^2) * (lineConstant a (0 : Fin 4 → ℝ) * lineConstant b p * lineConstant b (0 : Fin 4 → ℝ))
  have hd : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < 5 := by
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  have hi : Integrable (fun k : Fin 4 → ℝ => (1+‖k‖^2)^(-(5:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq hd
  apply (hi.const_mul C).mono'
  · have hc (m : ℝ) (hm : 0 < m) : Continuous (ordinaryBubblePropagator m) := by
      unfold ordinaryBubblePropagator
      apply Continuous.inv₀ (by fun_prop)
      intro k
      positivity
    exact ((hc a ha).mul (((hc b hb).comp (continuous_id.add continuous_const)).sub
      (hc b hb))).aestronglyMeasurable
  · apply ae_of_all
    intro k
    let R := 1 + ‖k‖^2
    have hR : 0 < R := by dsimp [R]; positivity
    have he₀ (m : ℝ) (hm : 0 < m) : ordinaryBubblePropagator m k ≤ lineConstant m (0 : Fin 4 → ℝ) * R⁻¹ := by
      simpa [R] using prop_bound hm (0 : Fin 4 → ℝ) k
    have h1 (m : ℝ) (q : Fin 4 → ℝ) : 0 ≤ ordinaryBubblePropagator m q := by
      unfold ordinaryBubblePropagator
      positivity
    rw [Real.norm_eq_abs, bubbleMomentumDifference_resolvent hb, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (h1 _ _) (h1 _ _)) (h1 _ _))]
    have hTri : ordinaryBubblePropagator a k * ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k ≤
        (lineConstant a (0 : Fin 4 → ℝ) * R⁻¹) *
        (lineConstant b p * R⁻¹) * (lineConstant b (0 : Fin 4 → ℝ) * R⁻¹) := by
      exact mul_le_mul
        (mul_le_mul (he₀ a ha) (prop_bound hb p k) (h1 _ _)
          ((h1 _ _).trans (he₀ a ha)))
        (he₀ b hb) (h1 _ _) (mul_nonneg ((h1 _ _).trans (he₀ a ha))
          ((h1 _ _).trans (prop_bound hb p k)))
    apply (mul_le_mul (num_bound p k) hTri
      (mul_nonneg (mul_nonneg (h1 _ _) (h1 _ _)) (h1 _ _))
      (by positivity)).trans
    change (8 * ‖p‖ + 4 * ‖p‖^2) * R^(1/2 : ℝ) * _ ≤ C * R^(-(5:ℝ)/2)
    have hpowers : R^(1/2 : ℝ) * R⁻¹ * R⁻¹ * R⁻¹ = R^(-(5:ℝ)/2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring
    rw [← hpowers]
    dsimp [C]
    exact le_of_eq (by ring)

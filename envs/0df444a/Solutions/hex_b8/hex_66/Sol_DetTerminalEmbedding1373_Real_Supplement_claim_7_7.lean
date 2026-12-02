-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.Supplement.claim_7_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:05:57.582979+00:00
-- url     : https://prove2.me/submissions/4ef61532-fdff-4544-ac6a-f66506b99474

import Mathlib
import Definitions.hex_c0.hex_fe.Def_DetTerminalEmbedding1373_Real_Supplement_roundedProjection
import Definitions.hex_ff.hex_83.Def_CalamaiMore_Convergence_proj

set_option autoImplicit false

namespace DetTerminalEmbedding1373.Real.Supplement

private lemma proj_unitBall_eq {m : ℕ} (x : E m) :
    CalamaiMore.Convergence.proj (unitBall m) x = (max 1 ‖x‖)⁻¹ • x := by
  let p : E m := (max 1 ‖x‖)⁻¹ • x
  have hp_mem : p ∈ unitBall m := by
    show ‖p‖ ≤ 1
    dsimp only [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 ‖x‖)))]
    have hpos : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 ‖x‖
  have hp_min : ∀ w ∈ unitBall m, ‖p - x‖ ≤ ‖w - x‖ := by
    intro w hw
    change ‖w‖ ≤ 1 at hw
    by_cases hx : ‖x‖ ≤ 1
    · have hp_eq : p = x := by
        dsimp only [p]; rw [max_eq_left hx, inv_one, one_smul]
      rw [hp_eq, sub_self, norm_zero]
      exact norm_nonneg _
    · push Not at hx
      have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx
      have hp_eq : p = (‖x‖)⁻¹ • x := by dsimp only [p]; rw [max_eq_right (le_of_lt hx)]
      have hpx : ‖p - x‖ = ‖x‖ - 1 := by
        rw [hp_eq]
        have hsub : (‖x‖)⁻¹ • x - x = ((‖x‖)⁻¹ - 1) • x := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hneg : (‖x‖)⁻¹ - 1 ≤ 0 := by
          have : (‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hx)
          linarith
        rw [abs_of_nonpos hneg, neg_sub, sub_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
      rw [hpx]
      have htri : ‖x‖ ≤ ‖w - x‖ + ‖w‖ := by
        have := norm_add_le (x - w) w
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      linarith
  have hex : ∃ z ∈ unitBall m, ∀ w ∈ unitBall m, ‖z - x‖ ≤ ‖w - x‖ := ⟨p, hp_mem, hp_min⟩
  unfold CalamaiMore.Convergence.proj CalamaiMore.Convergence.nearestPoint
  rw [dif_pos hex]
  set z := Classical.choose hex
  have hz_mem : z ∈ unitBall m := (Classical.choose_spec hex).1
  have hz_min : ∀ w ∈ unitBall m, ‖z - x‖ ≤ ‖w - x‖ := (Classical.choose_spec hex).2
  change ‖z‖ ≤ 1 at hz_mem
  have hz_le : ‖z - x‖ ≤ ‖p - x‖ := hz_min p hp_mem
  by_cases hx : ‖x‖ ≤ 1
  · have hp_eq : p = x := by dsimp only [p]; rw [max_eq_left hx, inv_one, one_smul]
    rw [hp_eq, sub_self, norm_zero] at hz_le
    have hz0 : ‖z - x‖ = 0 := le_antisymm hz_le (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz0)).trans hp_eq.symm
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    have hp_eq : p = (‖x‖)⁻¹ • x := by dsimp only [p]; rw [max_eq_right (le_of_lt hx)]
    have hpx : ‖p - x‖ = ‖x‖ - 1 := by
      rw [hp_eq]
      have hsub : (‖x‖)⁻¹ • x - x = ((‖x‖)⁻¹ - 1) • x := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hneg : (‖x‖)⁻¹ - 1 ≤ 0 := by
        have : (‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hx)
        linarith
      rw [abs_of_nonpos hneg, neg_sub, sub_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
    rw [hpx] at hz_le
    have hsq1 : ‖z - x‖ ^ 2 ≤ (‖x‖ - 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz_le 2
    rw [norm_sub_sq_real] at hsq1
    have hinner_ge : ‖z‖ ^ 2 + 2 * ‖x‖ - 1 ≤ 2 * inner ℝ z x := by linarith
    have hp_norm : ‖p‖ = 1 := by
      rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ (ne_of_gt hx_pos)]
    have hzp_sq : ‖z - p‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hp_norm, one_pow, hp_eq, real_inner_smul_right]
      have hmul : (‖x‖)⁻¹ * (‖z‖ ^ 2 + 2 * ‖x‖ - 1) ≤ (‖x‖)⁻¹ * (2 * inner ℝ z x) :=
        mul_le_mul_of_nonneg_left hinner_ge (inv_nonneg.mpr (le_of_lt hx_pos))
      have hkey : ‖z‖ ^ 2 - (‖x‖)⁻¹ * (‖z‖ ^ 2 + 2 * ‖x‖ - 1) + 1 =
          (1 - (‖x‖)⁻¹) * (‖z‖ ^ 2 - 1) := by
        field_simp [ne_of_gt hx_pos]; ring
      have hprod_np : (1 - (‖x‖)⁻¹) * (‖z‖ ^ 2 - 1) ≤ 0 := by
        have h1 : 0 ≤ 1 - (‖x‖)⁻¹ := by
          have : (‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hx)
          linarith
        have h2 : ‖z‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg z]
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      linarith
    have hzp0 : ‖z - p‖ = 0 := by nlinarith [norm_nonneg (z - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzp0)

private lemma abs_roundTowardZero_sub_le (N : ℤ) (a : ℚ) :
    |(roundTowardZero N a : ℝ) - (a : ℝ)| ≤ (2 : ℝ) ^ (-N) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := zpow_pos (by norm_num) N
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-N) := zpow_pos (by norm_num) (-N)
  have hinv : (2 : ℝ) ^ (-N) * (2 : ℝ) ^ N = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  unfold roundTowardZero
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hsign : ((SignType.sign a : SignType) : ℚ) = -1 := by
      rw [sign_neg hneg]; rfl
    rw [hsign]
    have ha_abs : |a| = -a := abs_of_neg hneg
    rw [ha_abs]
    push_cast
    have hfl1 : (⌊(2 : ℚ) ^ N * -a⌋ : ℝ) ≤ (2 : ℝ) ^ N * -(a : ℝ) := by
      have hq : (⌊(2 : ℚ) ^ N * -a⌋ : ℚ) ≤ (2 : ℚ) ^ N * -a := Int.floor_le _
      have hr := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at hr; exact hr
    have hfl2 : (2 : ℝ) ^ N * -(a : ℝ) - 1 < (⌊(2 : ℚ) ^ N * -a⌋ : ℝ) := by
      have hq : (2 : ℚ) ^ N * -a - 1 < (⌊(2 : ℚ) ^ N * -a⌋ : ℚ) := Int.sub_one_lt_floor _
      have hr := (Rat.cast_lt (K := ℝ)).mpr hq
      push_cast at hr; exact hr
    have hm1 : (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * -a⌋ : ℝ) ≤ -(a : ℝ) := by
      calc (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * -a⌋ : ℝ)
          ≤ (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * -(a : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl1 (le_of_lt h2neg_pos)
        _ = ((2 : ℝ) ^ (-N) * (2 : ℝ) ^ N) * -(a : ℝ) := by ring
        _ = -(a : ℝ) := by rw [hinv, one_mul]
    have hm2 : -(a : ℝ) - (2 : ℝ) ^ (-N) ≤ (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * -a⌋ : ℝ) := by
      have hlt : (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * -(a : ℝ) - 1) ≤
          (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * -a⌋ : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hfl2) (le_of_lt h2neg_pos)
      have heq : (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * -(a : ℝ) - 1) = -(a : ℝ) - (2 : ℝ) ^ (-N) := by
        calc (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * -(a : ℝ) - 1)
            = ((2 : ℝ) ^ (-N) * (2 : ℝ) ^ N) * -(a : ℝ) - (2 : ℝ) ^ (-N) := by ring
          _ = -(a : ℝ) - (2 : ℝ) ^ (-N) := by rw [hinv, one_mul]
      linarith
    rw [abs_le]
    constructor <;> linarith
  · simp [le_of_lt h2pos]
  · have hsign : ((SignType.sign a : SignType) : ℚ) = 1 := by
      rw [sign_pos hpos]; rfl
    rw [hsign]
    have ha_abs : |a| = a := abs_of_pos hpos
    rw [ha_abs]
    push_cast
    have hfl1 : (⌊(2 : ℚ) ^ N * a⌋ : ℝ) ≤ (2 : ℝ) ^ N * (a : ℝ) := by
      have hq : (⌊(2 : ℚ) ^ N * a⌋ : ℚ) ≤ (2 : ℚ) ^ N * a := Int.floor_le _
      have hr := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at hr; exact hr
    have hfl2 : (2 : ℝ) ^ N * (a : ℝ) - 1 < (⌊(2 : ℚ) ^ N * a⌋ : ℝ) := by
      have hq : (2 : ℚ) ^ N * a - 1 < (⌊(2 : ℚ) ^ N * a⌋ : ℚ) := Int.sub_one_lt_floor _
      have hr := (Rat.cast_lt (K := ℝ)).mpr hq
      push_cast at hr; exact hr
    have hm1 : (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * a⌋ : ℝ) ≤ (a : ℝ) := by
      calc (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * a⌋ : ℝ)
          ≤ (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl1 (le_of_lt h2neg_pos)
        _ = ((2 : ℝ) ^ (-N) * (2 : ℝ) ^ N) * (a : ℝ) := by ring
        _ = (a : ℝ) := by rw [hinv, one_mul]
    have hm2 : (a : ℝ) - (2 : ℝ) ^ (-N) ≤ (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * a⌋ : ℝ) := by
      have hlt : (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * (a : ℝ) - 1) ≤
          (2 : ℝ) ^ (-N) * (⌊(2 : ℚ) ^ N * a⌋ : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hfl2) (le_of_lt h2neg_pos)
      have heq : (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * (a : ℝ) - 1) = (a : ℝ) - (2 : ℝ) ^ (-N) := by
        calc (2 : ℝ) ^ (-N) * ((2 : ℝ) ^ N * (a : ℝ) - 1)
            = ((2 : ℝ) ^ (-N) * (2 : ℝ) ^ N) * (a : ℝ) - (2 : ℝ) ^ (-N) := by ring
          _ = (a : ℝ) - (2 : ℝ) ^ (-N) := by rw [hinv, one_mul]
      linarith
    rw [abs_le]
    constructor <;> linarith

end DetTerminalEmbedding1373.Real.Supplement

theorem solution (η : ℝ) (hη : 0 < η) (_hη' : η ≤ 1 / 2) (m : ℕ) (v : Fin m → ℚ) (r : ℚ)
    (N : ℤ) (hr : DetTerminalEmbedding1373.Real.Supplement.AdmissibleRadius (η ^ 2 / 1024) v r)
    (hN : Real.sqrt (m : ℝ) * (2 : ℝ) ^ (-N) ≤ η ^ 2 / 1024 / 4) :
    ‖DetTerminalEmbedding1373.Real.Supplement.toE
        (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) -
      CalamaiMore.Convergence.proj (DetTerminalEmbedding1373.Real.unitBall m)
        (DetTerminalEmbedding1373.Real.Supplement.toE v)‖ ≤ η ^ 2 / 1024 := by
  let ξ : ℝ := η ^ 2 / 1024
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  let x : DetTerminalEmbedding1373.Real.E m := DetTerminalEmbedding1373.Real.Supplement.toE v
  let y : DetTerminalEmbedding1373.Real.E m := ((r : ℝ))⁻¹ • x
  let p : DetTerminalEmbedding1373.Real.E m :=
    CalamaiMore.Convergence.proj (DetTerminalEmbedding1373.Real.unitBall m) x
  have hsqNorm : (DetTerminalEmbedding1373.Real.Supplement.sqNorm v : ℝ) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold DetTerminalEmbedding1373.Real.Supplement.sqNorm
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((v j : ℝ)) ^ 2 = ‖(v j : ℝ)‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  -- Step 1: ‖toE (roundedProjection v r N) - y‖ ≤ √m * 2^(-N) ≤ ξ / 4
  have hround_err : ‖DetTerminalEmbedding1373.Real.Supplement.toE
      (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y‖ ≤ ξ / 4 := by
    have hsq : ‖DetTerminalEmbedding1373.Real.Supplement.toE
        (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y‖ ^ 2 ≤
        (Real.sqrt (m : ℝ) * (2 : ℝ) ^ (-N)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ j : Fin m,
            ‖(DetTerminalEmbedding1373.Real.Supplement.toE
              (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y) j‖ ^ 2
          ≤ ∑ _j : Fin m, ((2 : ℝ) ^ (-N)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcoord : (DetTerminalEmbedding1373.Real.Supplement.toE
                (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y) j =
                (DetTerminalEmbedding1373.Real.Supplement.roundTowardZero N (v j / r) : ℝ) -
                ((v j / r : ℚ) : ℝ) := by
              simp [y, x, DetTerminalEmbedding1373.Real.Supplement.toE,
                DetTerminalEmbedding1373.Real.Supplement.roundedProjection, div_eq_inv_mul]
            rw [hcoord, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (DetTerminalEmbedding1373.Real.Supplement.abs_roundTowardZero_sub_le N (v j / r)) 2
        _ = (m : ℝ) * ((2 : ℝ) ^ (-N)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle1 : ‖DetTerminalEmbedding1373.Real.Supplement.toE
        (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y‖ ≤
        Real.sqrt (m : ℝ) * (2 : ℝ) ^ (-N) := by
      have hnn : 0 ≤ Real.sqrt (m : ℝ) * (2 : ℝ) ^ (-N) := by positivity
      nlinarith [norm_nonneg (DetTerminalEmbedding1373.Real.Supplement.toE
        (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y)]
    exact hle1.trans hN
  -- Step 2: ‖y - p‖ ≤ ξ / 4
  have hrad_err : ‖y - p‖ ≤ ξ / 4 := by
    have hp_eq : p = (max 1 ‖x‖)⁻¹ • x := DetTerminalEmbedding1373.Real.Supplement.proj_unitBall_eq x
    rw [hp_eq]
    by_cases hle1 : DetTerminalEmbedding1373.Real.Supplement.sqNorm v ≤ 1
    · have hr1 : r = 1 := hr.1 hle1
      have hx1 : ‖x‖ ≤ 1 := by
        have hsq1 : ‖x‖ ^ 2 ≤ 1 := by
          rw [← hsqNorm]; exact_mod_cast hle1
        nlinarith [norm_nonneg x]
      have hy_eq : y = x := by dsimp only [y]; rw [hr1]; simp
      rw [hy_eq, max_eq_left hx1, inv_one, one_smul, sub_self, norm_zero]
      linarith
    · push Not at hle1
      have hx_gt1 : 1 < ‖x‖ := by
        have hsq1 : (1 : ℝ) < ‖x‖ ^ 2 := by
          rw [← hsqNorm]; exact_mod_cast hle1
        nlinarith [norm_nonneg x]
      have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx_gt1
      have hsqrt_eq : Real.sqrt (DetTerminalEmbedding1373.Real.Supplement.sqNorm v : ℝ) = ‖x‖ := by
        rw [hsqNorm, Real.sqrt_sq (norm_nonneg x)]
      obtain ⟨hr_lo, hr_hi⟩ := hr.2 hle1
      rw [hsqrt_eq] at hr_lo hr_hi
      have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hx_pos hr_lo
      rw [max_eq_right (le_of_lt hx_gt1)]
      have hsub : y - (‖x‖)⁻¹ • x = ((r : ℝ)⁻¹ - (‖x‖)⁻¹) • x := by
        dsimp only [y]; rw [sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hdiff_np : (r : ℝ)⁻¹ - (‖x‖)⁻¹ ≤ 0 := by
        have := inv_anti₀ hx_pos hr_lo
        linarith
      rw [abs_of_nonpos hdiff_np, neg_sub, sub_mul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hfrac : 1 - (r : ℝ)⁻¹ * ‖x‖ = ((r : ℝ) - ‖x‖) / (r : ℝ) := by
        field_simp [ne_of_gt hr_pos]
      rw [hfrac, div_le_iff₀ hr_pos]
      have hr_hi' : (r : ℝ) ≤ (1 + ξ / 4) * ‖x‖ := hr_hi
      nlinarith
  -- Step 3: Triangle inequality
  have htri := norm_add_le
    (DetTerminalEmbedding1373.Real.Supplement.toE
      (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - y)
    (y - p)
  rw [sub_add_sub_cancel] at htri
  change ‖DetTerminalEmbedding1373.Real.Supplement.toE
      (DetTerminalEmbedding1373.Real.Supplement.roundedProjection v r N) - p‖ ≤ ξ
  linarith

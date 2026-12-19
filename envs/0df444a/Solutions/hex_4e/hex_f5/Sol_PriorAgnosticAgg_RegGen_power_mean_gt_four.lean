-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_gt_four
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:40:46.796608+00:00
-- url     : https://prove2.me/submissions/c3d06438-f3f4-4b83-8434-196b7709a57b

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ee.hex_80.Thm_PriorAgnosticAgg_RegGen_power_mean_gt

universe u

namespace PriorAgnosticAgg

namespace PMFour

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- one term of the weighted AM–GM step of Lyapunov's inequality -/
lemma amgm_term {z S2 Sp θ w p : ℝ} (hz : 0 < z) (hS2 : 0 < S2) (hSp : 0 < Sp) (hθ : 0 ≤ θ)
    (hw : 0 ≤ w) (hsum : θ + w = 1) (hexp : 2 * θ + p * w = 4) :
    z ^ 4 / (S2 ^ θ * Sp ^ w) ≤ θ * (z ^ 2 / S2) + w * (z ^ p / Sp) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := z ^ 2 / S2) (p₂ := z ^ p / Sp) hθ hw
    (div_nonneg (by positivity) hS2.le)
    (div_nonneg (Real.rpow_nonneg hz.le p) hSp.le) hsum
  have e : (z ^ 2 / S2) ^ θ * (z ^ p / Sp) ^ w = z ^ 4 / (S2 ^ θ * Sp ^ w) := by
    rw [Real.div_rpow (by positivity) hS2.le, Real.div_rpow (Real.rpow_nonneg hz.le p) hSp.le]
    have e1 : (z ^ 2) ^ θ = z ^ (2 * θ) := by
      rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le]; norm_num
    have e2 : (z ^ p) ^ w = z ^ (p * w) := by rw [← Real.rpow_mul hz.le]
    have e3 : z ^ (2 * θ) * z ^ (p * w) = z ^ 4 := by
      rw [← Real.rpow_add hz, hexp]; norm_num
    rw [e1, e2, div_mul_div_comm, e3]
  rw [e] at h; exact h

lemma poly_step2 (uu : ℝ) (hu0 : 0 < uu) (hu1 : uu ≤ 1 / 100) :
    (1 / 4 + uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu))) +
      2 / (2 + 100 * uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu))) *
        ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu)) - (1 / 4 + uu)) <
      1 / 16 + 3 / 2 * uu + uu ^ 2 := by
  have hq : 0 < 1200 * uu ^ 2 - 368 * uu + 13 := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * uu := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 + 100 * uu := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; linarith
  have hz0 : 0 < z := by rw [hz]; linarith
  rw [← hv, ← hz]
  have e1 : (1 + 8 * uu - 16 * uu ^ 2) / (4 * v) - (1 / 4 + uu) = 2 * uu / v := by
    rw [div_sub' (by positivity), div_eq_div_iff (by positivity) hv0.ne']
    rw [hv]; ring
  rw [e1]
  have e2 : (1 / 4 + uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * v)) +
      2 / z * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * v)) * (2 * uu / v) =
      ((1 + 4 * uu) * (1 + 8 * uu - 16 * uu ^ 2) * v * z + 16 * uu * (1 + 8 * uu - 16 * uu ^ 2)) /
        (16 * v ^ 2 * z) := by
    field_simp; ring
  rw [e2, div_lt_iff₀ (by positivity), hv, hz]
  nlinarith [mul_pos (mul_pos hu0 hu0) hq, mul_pos hu0 hu0, hu0]

/-- the key estimate: `M_p(1/2+ε, 1/2-ε)² > 1/4 + ε² + 2ε²/(1-4ε²)` for `ε² = (p-4)/100`, `4 < p < 5` -/
lemma key (p ε : ℝ) (hp4 : 4 < p) (hp5 : p < 5) (hε0 : 0 < ε) (hε : ε ^ 2 = (p - 4) / 100) :
    (1 + 8 * ε ^ 2 - 16 * (ε ^ 2) ^ 2) / (4 * (1 - 4 * ε ^ 2)) <
      ((((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p)) ^ 2 := by
  set uu := ε ^ 2 with huu
  have hu0 : 0 < uu := by positivity
  have hu1 : uu ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  set x := 1/2 + ε with hx
  set y := 1/2 - ε with hy
  have hx0 : 0 < x := by rw [hx]; linarith
  have hy0 : 0 < y := by rw [hy]; linarith
  set Sp := (x ^ p + y ^ p) / 2 with hSp
  have hSp0 : 0 < Sp := by
    rw [hSp]; have := Real.rpow_pos_of_pos hx0 p; have := Real.rpow_pos_of_pos hy0 p; positivity
  set S2 := (x ^ 2 + y ^ 2) / 2 with hS2
  have hS2e : S2 = 1 / 4 + uu := by rw [hS2, hx, hy, huu]; ring
  have hS20 : 0 < S2 := by rw [hS2e]; positivity
  set S4 := (x ^ 4 + y ^ 4) / 2 with hS4
  have hS4e : S4 = 1 / 16 + 3 / 2 * uu + uu ^ 2 := by rw [hS4, hx, hy, huu]; ring
  have hp2 : 0 < p - 2 := by linarith
  set w := 2 / (p - 2) with hw
  set θ := (p - 4) / (p - 2) with hθ
  have hw0 : 0 ≤ w := by positivity
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hp2.le
  have hsum : θ + w = 1 := by rw [hθ, hw]; field_simp; ring
  have hexp : 2 * θ + p * w = 4 := by rw [hθ, hw]; field_simp; ring
  -- Lyapunov: S4 ≤ S2^θ Sp^w
  have tx := amgm_term hx0 hS20 hSp0 hθ0 hw0 hsum hexp
  have ty := amgm_term hy0 hS20 hSp0 hθ0 hw0 hsum hexp
  have hden : 0 < S2 ^ θ * Sp ^ w := mul_pos (Real.rpow_pos_of_pos hS20 _) (Real.rpow_pos_of_pos hSp0 _)
  have hLy : S4 ≤ S2 ^ θ * Sp ^ w := by
    have hsumxy : x ^ 4 / (S2 ^ θ * Sp ^ w) + y ^ 4 / (S2 ^ θ * Sp ^ w) ≤ 2 := by
      have e1 : θ * (x ^ 2 / S2) + w * (x ^ p / Sp) + (θ * (y ^ 2 / S2) + w * (y ^ p / Sp)) = 2 := by
        have : θ * (x ^ 2 / S2) + θ * (y ^ 2 / S2) = 2 * θ := by
          rw [← mul_add, ← add_div, hS2]; field_simp
        have h2 : w * (x ^ p / Sp) + w * (y ^ p / Sp) = 2 * w := by
          rw [← mul_add, ← add_div, hSp]; field_simp
        linarith
      linarith
    rw [← add_div, div_le_iff₀ hden] at hsumxy
    rw [hS4]; linarith
  -- target T (closed form)
  set T := (1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu)) with hT
  have h14 : 0 < 1 - 4 * uu := by linarith
  have hT0 : 0 < T := by rw [hT]; apply div_pos (by nlinarith) (by positivity)
  -- Bernoulli: (T/S2)^w ≤ 1 + w (T/S2 - 1)
  have hB := rpow_one_add_le_one_add_mul_self (s := T / S2 - 1) (by
      have : 0 < T / S2 := div_pos hT0 hS20
      linarith) hw0 (by rw [hw, div_le_one hp2]; linarith)
  rw [show 1 + (T / S2 - 1) = T / S2 by ring] at hB
  have hpoly : S2 * T + w * T * (T - S2) < S4 := by
    have hwu : w = 2 / (2 + 100 * uu) := by rw [hw, hε]; congr 1; ring
    rw [hwu, hS4e, hS2e, hT]
    exact poly_step2 uu hu0 hu1
  have hBT : (T / S2) ^ w * (S2 * T) < S4 := by
    have e : (1 + w * (T / S2 - 1)) * (S2 * T) = S2 * T + w * T * (T - S2) := by
      field_simp; try ring
    calc (T / S2) ^ w * (S2 * T) ≤ (1 + w * (T / S2 - 1)) * (S2 * T) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := e
      _ < S4 := hpoly
  rw [Real.div_rpow hT0.le hS20.le] at hBT
  have hS2w : 0 < S2 ^ w := Real.rpow_pos_of_pos hS20 _
  have hTw : 0 < T ^ w := Real.rpow_pos_of_pos hT0 _
  have hθe : S2 ^ θ = S2 / S2 ^ w := by
    rw [show θ = 1 - w by linarith, Real.rpow_sub hS20, Real.rpow_one]
  rw [hθe] at hLy
  have h1 : T ^ (1 + w) < Sp ^ w := by
    rw [Real.rpow_add hT0, Real.rpow_one]
    have a1 : T ^ w * (S2 * T) < S4 * S2 ^ w := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hS2w] at hBT; linarith
    have a2 : S4 * S2 ^ w ≤ S2 * Sp ^ w := by
      have := mul_le_mul_of_nonneg_right hLy hS2w.le
      have e : S2 / S2 ^ w * Sp ^ w * S2 ^ w = S2 * Sp ^ w := by field_simp
      linarith
    have a3 : S2 * (T * T ^ w) < S2 * Sp ^ w := by linarith
    exact lt_of_mul_lt_mul_left a3 hS20.le
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hT0.le _) h1 (by positivity : (0:ℝ) < (p - 2) / p)
  rw [← Real.rpow_mul hT0.le, ← Real.rpow_mul hSp0.le] at h2
  have hp0 : p ≠ 0 := by linarith
  have e1 : (1 + w) * ((p - 2) / p) = 1 := by rw [hw]; field_simp; ring
  have e2 : w * ((p - 2) / p) = 2 / p := by rw [hw]; field_simp
  rw [e1, e2, Real.rpow_one] at h2
  have e3 : (Sp ^ (1 / p)) ^ 2 = Sp ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSp0.le]; congr 1; push_cast; ring
  rw [e3]; exact h2

end PMFour

/-- **Power means with `p > 4` are not general-minimax.** -/
theorem RegGen_power_mean_gt_four_aux (p : ℝ) (hp : 4 < p) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by
  rcases le_or_gt 5 p with h5 | h5
  · exact RegGen_power_mean_gt p (Or.inl h5)
  have hp0 : p ≠ 0 := by linarith
  set ε := Real.sqrt ((p - 4) / 100) with hεdef
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε : ε ^ 2 = (p - 4) / 100 := Real.sq_sqrt (by linarith)
  have hu1 : ε ^ 2 ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  have hb : 0 < 1 / 4 - ε ^ 2 := by linarith
  have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
    ((1/2 + ε) ^ 2) (1 / 4 - ε ^ 2) ((1/2 - ε) ^ 2) (by positivity) hb.le (by positivity)
    (by ring)).2.2.2
  have e1 : (1/2 + ε) ^ 2 / (1 / 4 - ε ^ 2 + (1/2 + ε) ^ 2) = 1/2 + ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  have e2 : (1/2 - ε) ^ 2 / (1 / 4 - ε ^ 2 + (1/2 - ε) ^ 2) = 1/2 - ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  rw [e1, e2, PMFour.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 + ε),
    PMFour.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 - ε)] at h
  refine lt_of_lt_of_le ?_ h
  rw [EReal.coe_lt_coe_iff]
  have hM := PMFour.key p ε hp h5 hε0 hε
  set M := (((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p) with hM_def
  have hswap : (((1/2 - ε) ^ p + (1/2 + ε) ^ p) / 2) ^ (1 / p) = M := by rw [hM_def, add_comm]
  rw [hswap]
  set T := (1 + 8 * ε ^ 2 - 16 * (ε ^ 2) ^ 2) / (4 * (1 - 4 * ε ^ 2)) with hT
  have h14 : (1 - 4 * ε ^ 2) ≠ 0 := by nlinarith
  have hid : 2 * (1 / 4 - ε ^ 2) * (1 / 4 - ε ^ 2 + T) = 1 / 4 := by
    rw [hT]; field_simp; ring
  nlinarith [mul_pos hb (sub_pos.2 hM)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : 4 < p) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) :=
  RegGen_power_mean_gt_four_aux.{u} p hp

-- Prove2me | solution 1 for CitySieve.nfs_heuristic
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:21.347081+00:00
-- url     : https://prove2.me/submissions/debe3961-1c04-4071-bf7d-e65f6975c96e

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

open Real

theorem cube_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem rpow_third_pos {x : ℝ} (hx : 0 < x) : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _

/-- Equal cubes of nonnegative reals. -/
theorem eq_of_cube_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 = y ^ 3) : x = y :=
  (pow_left_inj₀ hx hy (by norm_num : (3 : ℕ) ≠ 0)).mp h

/-- `3^(2/3) · (8/9)^(1/3) = 2`. -/
theorem a3_sq_mul_beta : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * nfsBeta = 2 := by
  have ha := cube_rpow_third (by norm_num : (0 : ℝ) ≤ 3)
  have hb : nfsBeta ^ 3 = 8 / 9 := cube_rpow_third (by norm_num)
  have ha0 := rpow_third_pos (by norm_num : (0 : ℝ) < 3)
  have hb0 : 0 < nfsBeta := rpow_third_pos (by norm_num)
  apply eq_of_cube_eq (by positivity) (by norm_num)
  rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, ha, hb]; norm_num

/-- `2 · (8/9)^(1/3) = (64/9)^(1/3)`. -/
theorem two_beta : 2 * nfsBeta = (64 / 9 : ℝ) ^ (1 / 3 : ℝ) := by
  have hb : nfsBeta ^ 3 = 8 / 9 := cube_rpow_third (by norm_num)
  have hb0 : 0 < nfsBeta := rpow_third_pos (by norm_num)
  apply eq_of_cube_eq (by positivity) (by positivity)
  rw [mul_pow, hb, cube_rpow_third (by norm_num)]; norm_num

end CitySieve


namespace CitySieve

open Real

noncomputable def a3 : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ)
noncomputable def hβ (ε : ℝ) : ℝ := nfsBeta + ε / 4
noncomputable def hκ (ε : ℝ) : ℝ := a3 + 2 / (a3 * hβ ε)
noncomputable def hg (ε : ℝ) : ℝ := hβ ε - hκ ε / 3
noncomputable def hC (ε : ℝ) : ℝ := Real.log (hκ ε + 3)
noncomputable def hδ (ε : ℝ) : ℝ := min 1 (3 * hg ε / (2 * hκ ε))

theorem a3_pos : 0 < a3 := rpow_third_pos (by norm_num)
theorem beta0_pos : 0 < nfsBeta := rpow_third_pos (by norm_num)
theorem a3_cube : a3 ^ 3 = 3 := cube_rpow_third (by norm_num)

theorem hβ_pos {ε : ℝ} (hε : 0 < ε) : 0 < hβ ε := by unfold hβ; linarith [beta0_pos]
theorem hκ_pos {ε : ℝ} (hε : 0 < ε) : 0 < hκ ε := by
  unfold hκ; have := a3_pos; have := hβ_pos hε; positivity

theorem hg_pos {ε : ℝ} (hε : 0 < ε) : 0 < hg ε := by
  have ha := a3_pos; have hb := beta0_pos; have hβp := hβ_pos hε
  have h2 : a3 ^ 2 * nfsBeta = 2 := a3_sq_mul_beta
  have hc := a3_cube
  -- 2 / (a3 β) < 2 / (a3 β0) = a3
  have hlt : 2 / (a3 * hβ ε) < a3 := by
    rw [div_lt_iff₀ (by positivity)]
    have : nfsBeta < hβ ε := by unfold hβ; linarith
    nlinarith [mul_lt_mul_of_pos_left this (by positivity : 0 < a3 ^ 2)]
  -- 2 a3 = 3 β0
  have h3 : 2 * a3 = 3 * nfsBeta := by
    have : a3 ^ 3 * nfsBeta = 3 * nfsBeta := by rw [hc]
    nlinarith
  unfold hg hκ
  have : nfsBeta < hβ ε := by unfold hβ; linarith
  linarith

theorem hδ_pos {ε : ℝ} (hε : 0 < ε) : 0 < hδ ε := by
  unfold hδ; have := hg_pos hε; have := hκ_pos hε
  exact lt_min one_pos (by positivity)

theorem hδ_le_one (ε : ℝ) : hδ ε ≤ 1 := min_le_left _ _

theorem hδ_mul {ε : ℝ} (hε : 0 < ε) : hδ ε * hκ ε / 3 ≤ hg ε / 2 := by
  have hk := hκ_pos hε
  have : hδ ε ≤ 3 * hg ε / (2 * hκ ε) := min_le_right _ _
  have := mul_le_mul_of_nonneg_right this hk.le
  rw [div_mul_eq_mul_div, mul_div_assoc] at this
  field_simp at this ⊢
  nlinarith

theorem hC_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ hC ε := by
  unfold hC; apply Real.log_nonneg; linarith [hκ_pos hε]

end CitySieve


namespace CitySieve

open Real

set_option maxHeartbeats 4000000 in
/-- Pointwise core of the NFS heuristic bound. -/
theorem heur_point {ε : ℝ} (hε : 0 < ε) (t lam s ℓ : ℝ) (ht : 1 ≤ t) (hlam : 0 ≤ lam)
    (hs : s = t * lam) (hℓ : ℓ = t * t * s) (hlogt : Real.log t ≤ lam / 3)
    (d m B : ℕ) (hd1 : a3 * t ≤ d) (hd2 : (d : ℝ) ≤ a3 * t + 1) (hm : 1 ≤ m)
    (hlogm : Real.log m ≤ ℓ / d)
    (hB1 : Real.exp (hβ ε * s) ≤ B) (hB2 : (B : ℝ) ≤ Real.exp (hβ ε * s) + 1)
    (h1 : (a3 * t + 3) + 2 * (hκ ε * hC ε * t + lam + 3 * hC ε) < hg ε / 2 * s)
    (h2 : 2 * (a3 * t + 2) ≤ hβ ε * s)
    (h3 : Real.log (4 * (3 + (a3 * t + 3) ^ 2)) ≤ ε / 2 * s) :
    (1 : ℝ) ≤ Real.log (Xbound m d B) / Real.log B ∧
    ((d : ℝ) + 2) * B < 2 * (B : ℝ) ^ 2 * smoothProb (Xbound m d B) B (hδ ε) ∧
    ((2 * (B : ℝ) + 1) * B + (((d + 2) * B : ℕ) : ℝ) ^ 2 ≤
      Real.exp ((2 * nfsBeta + ε) * s)) := by
  have ha3 := a3_pos
  have hβp := hβ_pos hε
  have hκp := hκ_pos hε
  have hgp := hg_pos hε
  have hCn := hC_nonneg hε
  have hδp := hδ_pos hε
  have hδ1 := hδ_le_one ε
  have hδm := hδ_mul hε
  have hβeq : hβ ε = hκ ε / 3 + hg ε := by unfold hg; ring
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd1
  have hexp1 : 1 ≤ Real.exp (hβ ε * s) := Real.one_le_exp (by positivity)
  have hB1' : (1 : ℝ) ≤ B := le_trans hexp1 hB1
  have hBpos : (0 : ℝ) < B := by linarith
  have hlogB : hβ ε * s ≤ Real.log B := by
    rw [← Real.log_exp (hβ ε * s)]; exact Real.log_le_log (Real.exp_pos _) hB1
  -- `log B > 0` needs `s > 0`; it follows from h1
  have hspos : 0 < s := by
    by_contra hcon; push Not at hcon
    have : s = 0 := le_antisymm hcon hs0
    rw [this, mul_zero] at h1
    nlinarith [mul_nonneg (mul_nonneg hκp.le hCn) (by linarith : (0:ℝ) ≤ t)]
  have hlogBpos : 0 < Real.log B := lt_of_lt_of_le (by positivity) hlogB
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  -- log X
  have hX : Real.log (Xbound m d B) =
      Real.log (2 * ((d : ℝ) + 1)) + 2 * Real.log m + ((d : ℝ) + 1) * Real.log B := by
    unfold Xbound; push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog2d : 0 ≤ Real.log (2 * ((d : ℝ) + 1)) := Real.log_nonneg (by linarith)
  set u := Real.log (Xbound m d B) / Real.log B with hu
  have hu_eq : u = ((d : ℝ) + 1) + (Real.log (2 * ((d : ℝ) + 1)) + 2 * Real.log m) / Real.log B := by
    rw [hu, hX]; field_simp; ring
  have hu1 : 1 ≤ u := by
    rw [hu_eq]; have : 0 ≤ (Real.log (2 * ((d : ℝ) + 1)) + 2 * Real.log m) / Real.log B := by
      positivity
    linarith
  refine ⟨hu1, ?_, ?_⟩
  · -- upper bound on u
    have hlm : 2 * Real.log m ≤ 2 * t * s / a3 := by
      have : ℓ / d ≤ t * s / a3 := by
        rw [div_le_div_iff₀ hd0 ha3, hℓ]
        nlinarith [mul_le_mul_of_nonneg_left hd1 (by positivity : (0:ℝ) ≤ t * s)]
      rw [show 2 * t * s / a3 = 2 * (t * s / a3) by ring]
      linarith
    have hl2 : Real.log (2 * ((d : ℝ) + 1)) ≤ hβ ε * s := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 * ((d : ℝ) + 1))
      linarith
    have hfrac : (Real.log (2 * ((d : ℝ) + 1)) + 2 * Real.log m) / Real.log B ≤
        1 + 2 * t / (a3 * hβ ε) := by
      rw [div_le_iff₀ hlogBpos]
      have e1 : Real.log (2 * ((d : ℝ) + 1)) ≤ 1 * Real.log B := by linarith
      have e2 : 2 * t * s / a3 ≤ 2 * t / (a3 * hβ ε) * Real.log B := by
        calc 2 * t * s / a3 = 2 * t / (a3 * hβ ε) * (hβ ε * s) := by
              field_simp
          _ ≤ 2 * t / (a3 * hβ ε) * Real.log B :=
              mul_le_mul_of_nonneg_left hlogB (by positivity)
      rw [add_mul, one_mul]
      linarith
    have huK : u ≤ hκ ε * t + 3 := by
      rw [hu_eq]
      have : hκ ε * t = a3 * t + 2 * t / (a3 * hβ ε) := by unfold hκ; ring
      linarith
    have hu0 : 0 < u := by linarith
    have hlogu : Real.log u ≤ hC ε + lam / 3 := by
      have : u ≤ (hκ ε + 3) * t := by nlinarith
      calc Real.log u ≤ Real.log ((hκ ε + 3) * t) := Real.log_le_log hu0 this
        _ = hC ε + Real.log t := by unfold hC; rw [Real.log_mul (by linarith) (by linarith)]
        _ ≤ hC ε + lam / 3 := by linarith
    have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    -- u log u ≤ κ s / 3 + R
    set R := hκ ε * hC ε * t + 3 * hC ε + lam with hR
    have hR0 : 0 ≤ R := by positivity
    have hulogu : u * Real.log u ≤ hκ ε * s / 3 + R := by
      calc u * Real.log u ≤ (hκ ε * t + 3) * (hC ε + lam / 3) :=
            mul_le_mul huK hlogu hlogu0 (by positivity)
        _ = hκ ε * s / 3 + R := by rw [hR, hs]; ring
    have hmain : (1 + hδ ε) * (u * Real.log u) ≤ (hκ ε / 3 + hg ε / 2) * s + 2 * R := by
      have hx0 : 0 ≤ u * Real.log u := by positivity
      calc (1 + hδ ε) * (u * Real.log u) ≤ (1 + hδ ε) * (hκ ε * s / 3 + R) :=
            mul_le_mul_of_nonneg_left hulogu (by linarith)
        _ = hκ ε * s / 3 + hδ ε * hκ ε / 3 * s + (1 + hδ ε) * R := by ring
        _ ≤ hκ ε * s / 3 + hg ε / 2 * s + 2 * R := by
            have h1' := mul_le_mul_of_nonneg_right hδm hs0
            have h2R : hδ ε * R ≤ R := mul_le_of_le_one_left hR0 hδ1
            have : (1 + hδ ε) * R = R + hδ ε * R := by ring
            linarith
        _ = (hκ ε / 3 + hg ε / 2) * s + 2 * R := by ring
    have hlogd2 : Real.log ((d : ℝ) + 2) ≤ a3 * t + 3 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (d : ℝ) + 2)
      linarith
    -- compare logarithms
    have hkey : Real.log ((d : ℝ) + 2) + Real.log B <
        Real.log 2 + 2 * Real.log B + Real.log u * (-(u * (1 + hδ ε))) := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : Real.log u * (-(u * (1 + hδ ε))) = -((1 + hδ ε) * (u * Real.log u)) := by ring
      rw [this]
      rw [hβeq] at hlogB
      nlinarith
    have hsp : smoothProb (Xbound m d B) B (hδ ε) = Real.exp (Real.log u * (-(u * (1 + hδ ε)))) := by
      unfold smoothProb; rw [← hu, Real.rpow_def_of_pos hu0]
    rw [hsp]
    have lhs : ((d : ℝ) + 2) * B = Real.exp (Real.log ((d : ℝ) + 2) + Real.log B) := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hBpos]
    have rhs : 2 * (B : ℝ) ^ 2 * Real.exp (Real.log u * (-(u * (1 + hδ ε)))) =
        Real.exp (Real.log 2 + 2 * Real.log B + Real.log u * (-(u * (1 + hδ ε)))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
        show (2 : ℝ) * Real.log B = Real.log ((B : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [lhs, rhs]
    exact Real.exp_lt_exp.mpr hkey
  · -- cost bound
    have hBle : (B : ℝ) ≤ 2 * Real.exp (hβ ε * s) := by linarith
    have hd2' : (d : ℝ) + 2 ≤ a3 * t + 3 := by linarith
    have hK : 0 < 4 * (3 + (a3 * t + 3) ^ 2) := by positivity
    have hcost : (2 * (B : ℝ) + 1) * B + (((d + 2) * B : ℕ) : ℝ) ^ 2 ≤
        (3 + (a3 * t + 3) ^ 2) * (B : ℝ) ^ 2 := by
      push_cast
      have : ((d : ℝ) + 2) ^ 2 ≤ (a3 * t + 3) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hd2'
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ (B:ℝ)^2)]
    have hB2' : (B : ℝ) ^ 2 ≤ 4 * Real.exp (2 * (hβ ε * s)) := by
      have : (B : ℝ) ^ 2 ≤ (2 * Real.exp (hβ ε * s)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hBle 2
      calc (B : ℝ) ^ 2 ≤ (2 * Real.exp (hβ ε * s)) ^ 2 := this
        _ = 4 * Real.exp (2 * (hβ ε * s)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    calc (2 * (B : ℝ) + 1) * B + (((d + 2) * B : ℕ) : ℝ) ^ 2
        ≤ (3 + (a3 * t + 3) ^ 2) * (B : ℝ) ^ 2 := hcost
      _ ≤ (3 + (a3 * t + 3) ^ 2) * (4 * Real.exp (2 * (hβ ε * s))) :=
          mul_le_mul_of_nonneg_left hB2' (by positivity)
      _ = Real.exp (Real.log (4 * (3 + (a3 * t + 3) ^ 2)) + 2 * (hβ ε * s)) := by
          rw [Real.exp_add, Real.exp_log hK]; ring
      _ ≤ Real.exp ((2 * nfsBeta + ε) * s) := by
          apply Real.exp_le_exp.mpr
          unfold hβ at *
          nlinarith

end CitySieve


namespace CitySieve

open Real Filter

/-- Margin conditions from three scale facts. -/
theorem margins {ε : ℝ} (hε : 0 < ε) (η M t lam s : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηg : η * (5 + 6 * hC ε) ≤ hg ε / 4) (hηβ : 4 * η ≤ hβ ε / 2)
    (hηε : (Real.log (4 * (3 + (a3 + 3) ^ 2)) + 1) * η ≤ ε / 2)
    (hM0 : 0 < M) (hMg : (a3 + 2 * hκ ε * hC ε) / M < hg ε / 8) (hMβ : 2 * a3 / M ≤ hβ ε / 2)
    (ht1 : 1 ≤ t) (hlam1 : 1 ≤ lam) (htM : t * M ≤ s) (hlamη : lam ≤ η * s) (h1η : 1 ≤ η * s)
    (hlogt : Real.log t ≤ lam / 3) :
    (a3 * t + 3) + 2 * (hκ ε * hC ε * t + lam + 3 * hC ε) < hg ε / 2 * s ∧
    2 * (a3 * t + 2) ≤ hβ ε * s ∧
    Real.log (4 * (3 + (a3 * t + 3) ^ 2)) ≤ ε / 2 * s := by
  have ha3 := a3_pos
  have hgp := hg_pos hε
  have hβp := hβ_pos hε
  have hκp := hκ_pos hε
  have hCn := hC_nonneg hε
  have hs : 0 < s := by nlinarith
  have htle : t ≤ s / M := by rw [le_div_iff₀ hM0]; exact htM
  -- (a3 + 2κC) t ≤ (g/8) s
  have hA : (a3 + 2 * hκ ε * hC ε) * t ≤ hg ε / 8 * s := by
    have hA0 : 0 ≤ a3 + 2 * hκ ε * hC ε := by positivity
    calc (a3 + 2 * hκ ε * hC ε) * t ≤ (a3 + 2 * hκ ε * hC ε) * (s / M) :=
          mul_le_mul_of_nonneg_left htle hA0
      _ = (a3 + 2 * hκ ε * hC ε) / M * s := by ring
      _ ≤ hg ε / 8 * s := mul_le_mul_of_nonneg_right hMg.le hs.le
  have hB : (5 + 6 * hC ε) * 1 ≤ (5 + 6 * hC ε) * (η * s) :=
    mul_le_mul_of_nonneg_left h1η (by positivity)
  have hB' : (5 + 6 * hC ε) * (η * s) ≤ hg ε / 4 * s := by
    rw [← mul_assoc, mul_comm (5 + 6 * hC ε) η]
    exact mul_le_mul_of_nonneg_right hηg hs.le
  refine ⟨?_, ?_, ?_⟩
  · -- lam ≤ η s, constants ≤ (3 + 6C) η s
    have : 2 * lam ≤ 2 * (η * s) := by linarith
    nlinarith
  · have h2t : 2 * a3 * t ≤ hβ ε / 2 * s := by
      calc 2 * a3 * t ≤ 2 * a3 * (s / M) := mul_le_mul_of_nonneg_left htle (by positivity)
        _ = 2 * a3 / M * s := by ring
        _ ≤ hβ ε / 2 * s := mul_le_mul_of_nonneg_right hMβ hs.le
    have h4 : 4 ≤ hβ ε / 2 * s := by
      calc (4 : ℝ) = 4 * 1 := by ring
        _ ≤ 4 * (η * s) := by linarith
        _ = 4 * η * s := by ring
        _ ≤ hβ ε / 2 * s := mul_le_mul_of_nonneg_right hηβ hs.le
    linarith
  · set K := 4 * (3 + (a3 + 3) ^ 2)
    have hK1 : 1 ≤ K := by simp only [K]; nlinarith [sq_nonneg (a3 + 3)]
    have hle : 4 * (3 + (a3 * t + 3) ^ 2) ≤ K * t ^ 2 := by
      simp only [K]
      have : a3 * t + 3 ≤ (a3 + 3) * t := by nlinarith
      have h' : (a3 * t + 3) ^ 2 ≤ ((a3 + 3) * t) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      have h3 : (3 : ℝ) ≤ 3 * t ^ 2 := by nlinarith
      nlinarith
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
    calc Real.log (4 * (3 + (a3 * t + 3) ^ 2)) ≤ Real.log (K * t ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log K + 2 * Real.log t := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ Real.log K * (η * s) + 2 * (η * s) / 3 := by
          have := mul_le_mul_of_nonneg_left h1η hlogK
          nlinarith
      _ ≤ (Real.log K + 1) * η * s := by nlinarith
      _ ≤ ε / 2 * s := mul_le_mul_of_nonneg_right hηε hs.le

end CitySieve


namespace CitySieve

open Real Filter

/-- Scale facts for `t = (ℓ/λ)^(1/3)`, `s = ℓ^(1/3) λ^(2/3)`. -/
theorem scale (ℓ lam η M : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hlam : lam = Real.log ℓ)
    (hlamM : M ≤ lam) (hlam1 : 1 ≤ lam) (hratio : lam / ℓ ≤ η ^ 3) (hℓ0 : 0 < ℓ) :
    let a := ℓ ^ (1 / 3 : ℝ); let b := lam ^ (1 / 3 : ℝ)
    (a / b) * lam = a * b ^ 2 ∧ ℓ = (a / b) * (a / b) * (a * b ^ 2) ∧ 1 ≤ a / b ∧
      (a / b) * M ≤ a * b ^ 2 ∧ lam ≤ η * (a * b ^ 2) ∧ 1 ≤ η * (a * b ^ 2) ∧
      Real.log (a / b) ≤ lam / 3 := by
  intro a b
  have ha0 : 0 < a := rpow_third_pos hℓ0
  have hb0 : 0 < b := rpow_third_pos (by linarith)
  have ha3 : a ^ 3 = ℓ := cube_rpow_third hℓ0.le
  have hb3 : b ^ 3 = lam := cube_rpow_third (by linarith)
  have hbη : b ≤ η * a := by
    have h1 : b ^ 3 ≤ (η * a) ^ 3 := by
      rw [mul_pow, ha3, hb3]; rw [div_le_iff₀ hℓ0] at hratio; linarith
    exact (pow_le_pow_iff_left₀ hb0.le (by positivity) (by norm_num)).mp h1
  have hab : b ≤ a := le_trans hbη (by nlinarith)
  have hs_eq : (a / b) * lam = a * b ^ 2 := by rw [← hb3]; field_simp
  refine ⟨hs_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ha3]; field_simp
  · rw [le_div_iff₀ hb0]; linarith
  · rw [← hs_eq]; exact mul_le_mul_of_nonneg_left hlamM (by positivity)
  · rw [← hb3]
    calc b ^ 3 = b * b ^ 2 := by ring
      _ ≤ (η * a) * b ^ 2 := mul_le_mul_of_nonneg_right hbη (by positivity)
      _ = η * (a * b ^ 2) := by ring
  · have : lam ≤ η * (a * b ^ 2) := by
      rw [← hb3]
      calc b ^ 3 = b * b ^ 2 := by ring
        _ ≤ (η * a) * b ^ 2 := mul_le_mul_of_nonneg_right hbη (by positivity)
        _ = η * (a * b ^ 2) := by ring
    linarith
  · rw [Real.log_div ha0.ne' hb0.ne']
    have hla : Real.log a = lam / 3 := by
      simp only [a]; rw [Real.log_rpow hℓ0, ← hlam]; ring
    have hlb : 0 ≤ Real.log b := Real.log_nonneg (by
      have : (1 : ℝ) ≤ b ^ 3 := by rw [hb3]; exact hlam1
      by_contra h; push Not at h
      have : b ^ 3 < 1 := by
        calc b ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ h hb0.le (by norm_num)
          _ = 1 := by norm_num
      linarith)
    linarith

theorem region_card (B : ℕ) : ((region B).card : ℝ) = (2 * B + 1) * B := by
  unfold region
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  have h2 : ((B : ℤ) + 1 - 1).toNat = B := by omega
  rw [h1, h2]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem nfs_heuristic' (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) *
          psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) ≤
        (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card *
          (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) →
      (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) *
          smoothProb (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) δ ≤
        psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
          (nfsBound (nfsBeta + ε / 4) n) →
      (nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n <
          (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card ∧
        ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) +
            (((nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n : ℕ) : ℝ) ^ 2 ≤
          Lfun (1 / 3) ((64 / 9 : ℝ) ^ (1 / 3 : ℝ) + ε) n := by
  have ha3 := a3_pos
  have hgp := hg_pos hε
  have hβp := hβ_pos hε
  have hκp := hκ_pos hε
  have hCn := hC_nonneg hε
  set K := 4 * (3 + (a3 + 3) ^ 2)
  have hK1 : 1 ≤ K := by simp only [K]; nlinarith [sq_nonneg (a3 + 3)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  -- choice of η and M
  set η := min (min 1 (hg ε / (4 * (5 + 6 * hC ε))))
    (min (hβ ε / 8) (ε / (2 * (Real.log K + 1)))) with hηdef
  have hη0 : 0 < η := by
    simp only [hηdef]
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hηg : η * (5 + 6 * hC ε) ≤ hg ε / 4 := by
    have : η ≤ hg ε / (4 * (5 + 6 * hC ε)) := le_trans (min_le_left _ _) (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hηβ : 4 * η ≤ hβ ε / 2 := by
    have : η ≤ hβ ε / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hηε : (Real.log K + 1) * η ≤ ε / 2 := by
    have : η ≤ ε / (2 * (Real.log K + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set M := 8 * (a3 + 2 * hκ ε * hC ε) / hg ε + 4 * a3 / hβ ε + 1 with hMdef
  have hM0 : 0 < M := by positivity
  have hMg : (a3 + 2 * hκ ε * hC ε) / M < hg ε / 8 := by
    rw [div_lt_iff₀ hM0]
    have : 8 * (a3 + 2 * hκ ε * hC ε) / hg ε < M := by
      simp only [hMdef]; have : 0 < 4 * a3 / hβ ε := by positivity
      linarith
    rw [div_lt_iff₀ hgp] at this; linarith
  have hMβ : 2 * a3 / M ≤ hβ ε / 2 := by
    rw [div_le_iff₀ hM0]
    have : 4 * a3 / hβ ε ≤ M := by
      simp only [hMdef]; have : 0 ≤ 8 * (a3 + 2 * hκ ε * hC ε) / hg ε := by positivity
      linarith
    rw [div_le_iff₀ hβp] at this; linarith
  refine ⟨hδ ε, hδ_pos hε, ?_⟩
  -- eventual facts
  have hℓt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlamt : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hℓt
  have hrat : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hE1 := hlamt.eventually_ge_atTop (max M 1)
  have hE2 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log n) / Real.log n < η ^ 3 :=
    (hrat.comp hℓt) (Iio_mem_nhds (by positivity))
  filter_upwards [hE1, hE2] with n hn1 hn2
  intro H1 H2
  set ℓ := Real.log n with hℓdef
  set lam := Real.log ℓ with hlamdef
  have hlam1 : 1 ≤ lam := le_trans (le_max_right _ _) hn1
  have hlamM : M ≤ lam := le_trans (le_max_left _ _) hn1
  have hℓ0 : 0 < ℓ := by
    have hnn : 0 ≤ ℓ := Real.log_natCast_nonneg n
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have : lam = 0 := by simp [hlamdef, ← h]
      linarith
  obtain ⟨hs_eq, hℓ_eq, ht1, htM, hlamη, h1η, hlogt⟩ :=
    scale ℓ lam η M hη0 hη1 rfl hlamM hlam1 hn2.le hℓ0
  set a := ℓ ^ (1 / 3 : ℝ)
  set b := lam ^ (1 / 3 : ℝ)
  set t := a / b
  set s := a * b ^ 2
  obtain ⟨h1, h2, h3⟩ := margins hε η M t lam s hη0 hη1 hηg hηβ hηε hM0 hMg hMβ ht1 hlam1
    htM hlamη h1η hlogt
  have ha0 : 0 < a := rpow_third_pos hℓ0
  have hb0 : 0 < b := rpow_third_pos (by linarith)
  have hn1' : (1 : ℝ) ≤ n := by
    by_contra h; push Not at h
    have : ℓ ≤ 0 := Real.log_nonpos (by positivity) h.le
    linarith
  -- degree
  have hdeg : (3 * ℓ / lam) ^ (1 / 3 : ℝ) = a3 * t := by
    apply eq_of_cube_eq (by positivity) (by positivity)
    rw [cube_rpow_third (by positivity), mul_pow, a3_cube, div_pow,
      cube_rpow_third hℓ0.le, cube_rpow_third (by linarith)]
    ring
  set d := nfsDegree n with hddef
  have hd1 : a3 * t ≤ d := by
    simp only [hddef, nfsDegree]; rw [← hℓdef, ← hlamdef, hdeg]; exact Nat.le_ceil _
  have hd2 : (d : ℝ) ≤ a3 * t + 1 := by
    simp only [hddef, nfsDegree]; rw [← hℓdef, ← hlamdef, hdeg]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd1
  -- base
  set m := nfsBase n with hmdef
  have hroot : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow hn1' (by positivity)
  have hm1 : 1 ≤ m := by
    simp only [hmdef, nfsBase, ← hddef]; exact Nat.one_le_floor_iff _ |>.mpr hroot
  have hlogm : Real.log m ≤ ℓ / d := by
    have hmle : (m : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
      simp only [hmdef, nfsBase, ← hddef]; exact Nat.floor_le (by positivity)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    calc Real.log m ≤ Real.log ((n : ℝ) ^ (1 / (d : ℝ))) := Real.log_le_log hm0 hmle
      _ = ℓ / d := by rw [Real.log_rpow (by positivity)]; ring
  -- smoothness bound
  have hL : ∀ c : ℝ, Lfun (1 / 3) c n = Real.exp (c * s) := by
    intro c
    unfold Lfun
    rw [← hℓdef, ← hlamdef]
    have : lam ^ (1 - 1 / 3 : ℝ) = b ^ 2 := by
      simp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [this]; simp only [s, a]; ring_nf
  set B := nfsBound (nfsBeta + ε / 4) n with hBdef
  have hB1 : Real.exp (hβ ε * s) ≤ B := by
    simp only [hBdef, nfsBound]; rw [hL]; exact Nat.le_ceil _
  have hB2 : (B : ℝ) ≤ Real.exp (hβ ε * s) + 1 := by
    simp only [hBdef, nfsBound]; rw [hL]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hu1, hC1, hC2⟩ := heur_point hε t lam s ℓ ht1 (by linarith) hs_eq.symm hℓ_eq hlogt
    d m B hd1 hd2 hm1 hlogm hB1 hB2 h1 h2 h3
  refine ⟨?_, ?_⟩
  · -- relations
    have hBpos : (0 : ℝ) < B := lt_of_lt_of_le (Real.exp_pos _) hB1
    have hX : (0 : ℝ) < Xbound m d B := by
      unfold Xbound; have : (0 : ℝ) < m := by exact_mod_cast hm1
      push_cast; positivity
    have hsp0 : 0 ≤ smoothProb (Xbound m d B) B (hδ ε) := by
      unfold smoothProb
      exact Real.rpow_nonneg (div_nonneg (Real.log_nonneg (by
        have h0 : 0 < Xbound m d B := by exact_mod_cast hX
        have : 1 ≤ Xbound m d B := h0
        exact_mod_cast this)) (Real.log_nonneg (by
          have : (1 : ℝ) ≤ B := le_trans (Real.one_le_exp (by
            have : 0 ≤ s := by positivity
            positivity)) hB1
          exact this))) _
    have hR : (2 : ℝ) * B ^ 2 ≤ (region B).card := by
      rw [region_card]
      have : (2 * (B : ℝ) + 1) * B = 2 * B ^ 2 + B := by ring
      linarith
    have hcnt : ((region B).card : ℝ) * smoothProb (Xbound m d B) B (hδ ε) ≤
        (relations n m d B B).card := by
      have := mul_le_mul_of_nonneg_left H2 (Nat.cast_nonneg (region B).card)
      have h' : ((region B).card : ℝ) * ((Xbound m d B : ℝ) * smoothProb (Xbound m d B) B (hδ ε))
          ≤ (relations n m d B B).card * (Xbound m d B : ℝ) := le_trans this H1
      have : ((region B).card : ℝ) * smoothProb (Xbound m d B) B (hδ ε) * (Xbound m d B : ℝ) ≤
          (relations n m d B B).card * (Xbound m d B : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hX
    have : ((d : ℝ) + 2) * B < (relations n m d B B).card := by
      calc ((d : ℝ) + 2) * B < 2 * (B : ℝ) ^ 2 * smoothProb (Xbound m d B) B (hδ ε) := hC1
        _ ≤ ((region B).card : ℝ) * smoothProb (Xbound m d B) B (hδ ε) :=
            mul_le_mul_of_nonneg_right hR hsp0
        _ ≤ _ := hcnt
    exact_mod_cast this
  · rw [region_card, hL, ← two_beta]; exact hC2

end CitySieve

open CitySieve

set_option maxHeartbeats 4000000 in

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) *
          psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) ≤
        (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card *
          (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) →
      (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) *
          smoothProb (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) δ ≤
        psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
          (nfsBound (nfsBeta + ε / 4) n) →
      (nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n <
          (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card ∧
        ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) +
            (((nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n : ℕ) : ℝ) ^ 2 ≤
          Lfun (1 / 3) ((64 / 9 : ℝ) ^ (1 / 3 : ℝ) + ε) n := by
  apply CitySieve.nfs_heuristic' <;> assumption

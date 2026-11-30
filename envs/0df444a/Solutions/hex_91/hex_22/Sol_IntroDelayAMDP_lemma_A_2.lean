-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:24.625601+00:00
-- url     : https://prove2.me/submissions/159904a0-a24b-4c5f-833f-515609983657

import Mathlib
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams

namespace IntroDelayAMDP.A2Aux

theorem core (C S A H K d ι ν η θ x y : ℝ) (M : ℕ) (hC : 1 ≤ C) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : 0 ≤ d) (hdK : d ≤ K) (hι : 20 ≤ ι) (hν : ν = 10 * ι ^ 2)
    (hx : x = 1 / (C ^ 3 * H ^ 2 * (ν + H) * (ι + d)))
    (hy : y = Real.sqrt ((H * Real.log A + ι ^ 3) / (H ^ 3 * (ν + H) * ι * S * A * K)))
    (hη : η = min x y) (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hM : M = Nat.ceil (4 * ι / θ)) :
    0 < θ ∧ (θ ≤ 1 / C ∧ C * ν * η * H ^ 3 ≤ H * θ) ∧
      ((M : ℝ) + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ 8 / C ^ 2 + 4 / C ^ 3 ∧
      1 / θ ≤ C * (1 + d) + Real.sqrt (S * A * K) := by
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hι0 : 0 < ι := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hxpos : 0 < x := by rw [hx]; positivity
  have hNpos : 0 < (H * Real.log A + ι ^ 3) / (H ^ 3 * (ν + H) * ι * S * A * K) := by positivity
  have hypos : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hNpos
  have hηpos : 0 < η := by rw [hη]; exact lt_min hxpos hypos
  have hηx : η ≤ x := by rw [hη]; exact min_le_left _ _
  have hD : 0 < C ^ 2 * H ^ 2 * (ν + H) * ι := by positivity
  have hθpos : 0 < θ := by rw [hθ]; positivity
  -- θ ≤ C²xH²(ν+H)ι = ι/(C(ι+d))
  have hθx : θ ≤ ι / (C * (ι + d)) := by
    rw [hθ]
    calc C ^ 2 * η * H ^ 2 * (ν + H) * ι ≤ C ^ 2 * x * H ^ 2 * (ν + H) * ι := by gcongr
      _ = ι / (C * (ι + d)) := by rw [hx]; field_simp
  have hθC : θ ≤ 1 / C := by
    refine hθx.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hθpos, ⟨hθC, ?_⟩, ?_, ?_⟩
  · rw [hθ]
    have h0 : ν + H ≤ C * (ν + H) := le_mul_of_one_le_left (by linarith) hC
    have h1 : C * (ν + H) ≤ C * (ν + H) * ι := le_mul_of_one_le_right (by positivity) (by linarith)
    have : ν ≤ C * (ν + H) * ι := by linarith
    have h2 : 0 ≤ C * η * H ^ 3 := by positivity
    nlinarith
  · have hM1 : (M : ℝ) ≤ 4 * ι / θ + 1 := by
      rw [hM]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hA1 : 4 * ι / θ * η * H ^ 2 * (ν + 2 * H) ≤ 8 / C ^ 2 := by
      rw [hθ]
      have : 4 * ι / (C ^ 2 * η * H ^ 2 * (ν + H) * ι) * η * H ^ 2 * (ν + 2 * H) =
          4 * (ν + 2 * H) / (C ^ 2 * (ν + H)) := by field_simp
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C ^ 2 := by positivity
      nlinarith
    have hA2 : (1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ 4 / C ^ 3 := by
      calc (1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ (1 + 2 * d) * x * H ^ 2 * (2 * (ν + H)) := by
            gcongr; linarith
        _ = 2 * (1 + 2 * d) / (C ^ 3 * (ι + d)) := by rw [hx]; field_simp
        _ ≤ 4 / C ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ C ^ 3 := by positivity
            nlinarith
    have : ((M : ℝ) + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤
        (4 * ι / θ + 1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) := by gcongr
    nlinarith
  · -- 1/θ bound by cases on η
    rcases min_choice x y with h | h <;> rw [← hη] at h
    · have : 1 / θ = C * (ι + d) / ι := by rw [hθ, h, hx]; field_simp
      rw [this]
      have h1 : C * (ι + d) / ι ≤ C * (1 + d) := by
        rw [div_le_iff₀ hι0]
        have : C * d ≤ C * d * ι := le_mul_of_one_le_right (by positivity) (by linarith)
        calc C * (ι + d) = C * ι + C * d := by ring
          _ ≤ C * ι + C * d * ι := by linarith
          _ = C * (1 + d) * ι := by ring
      have := Real.sqrt_nonneg (S * A * K)
      linarith
    · -- 1 ≤ sqrt(SAK) θ
      have hq : 1 ≤ Real.sqrt (S * A * K) * θ := by
        have hsq : (Real.sqrt (S * A * K) * θ) ^ 2 =
            C ^ 4 * (H * Real.log A + ι ^ 3) * H * (ν + H) * ι := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hθ, h, hy, mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt hNpos.le]
          field_simp
        have h1 : 1 ≤ C ^ 4 * (H * Real.log A + ι ^ 3) * H * (ν + H) * ι := by
          have h2 : 1 ≤ C ^ 4 := one_le_pow₀ hC
          have h3 : 1 ≤ ι ^ 3 := one_le_pow₀ (by linarith)
          have h4 : 0 ≤ H * Real.log A := by positivity
          have h4' : 1 ≤ H * Real.log A + ι ^ 3 := by linarith
          have h8 : 1 ≤ ν + H := by linarith
          have h5 := one_le_mul_of_one_le_of_one_le h2 h4'
          have h6 := one_le_mul_of_one_le_of_one_le h5 hH
          have h7 := one_le_mul_of_one_le_of_one_le h6 h8
          exact one_le_mul_of_one_le_of_one_le h7 (by linarith)
        have hpos : 0 ≤ Real.sqrt (S * A * K) * θ := by positivity
        exact (sq_le_sq₀ zero_le_one hpos).1 (by rw [one_pow, hsq]; exact h1)
      have : 1 / θ ≤ Real.sqrt (S * A * K) := by
        rw [div_le_iff₀ hθpos]; linarith
      have : 0 ≤ C * (1 + d) := by positivity
      linarith


theorem log6_lt : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem params (C : ℝ) (hC : Real.exp 10 ≤ C) (S A H K dbar : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : dbar ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let p := tabParams C dbar S A H K δ
    1 ≤ C ∧ 20 ≤ p.iota ∧ 0 < p.eta ∧ 0 < p.theta ∧
    (p.theta ≤ 1 / C ∧ p.c1 * p.eta * (H : ℝ) ^ 3 ≤ (H : ℝ) * p.theta) ∧
      ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 * (p.nu + 2 * H) ≤ 8 / C ^ 2 + 4 / C ^ 3 ∧
      Real.logb 2 (2 / p.theta) ≤ p.iota := by
  intro p
  have hC1 : 1 ≤ C := le_trans (by have := Real.add_one_le_exp 10; linarith) hC
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd' : (0 : ℝ) ≤ dbar := by positivity
  have hdK : (dbar : ℝ) ≤ K := by exact_mod_cast hd
  have hSAH : (1 : ℝ) ≤ S * A * H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hS' hA') hH'
  have hY : C ≤ C * S * A * H * K := by
    have := one_le_mul_of_one_le_of_one_le hSAH hK'
    calc C = C * 1 := by ring
      _ ≤ C * (S * A * H * K) := by gcongr
      _ = C * S * A * H * K := by ring
  have hXY : C * S * A * H * K ≤ C * S * A * H * K / δ :=
    le_div_self (by positivity) hδ hδ1.le
  have hLX : 10 ≤ Real.log (C * S * A * H * K / δ) := by
    have := Real.log_le_log (Real.exp_pos 10) (hC.trans (hY.trans hXY))
    rwa [Real.log_exp] at this
  have hι : 20 ≤ p.iota := by show 20 ≤ 2 * Real.log (C * S * A * H * K / δ); linarith
  obtain ⟨hθ, hP1, hP2, hinv⟩ := core C S A H K dbar p.iota p.nu p.eta p.theta
    (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + dbar)))
    (Real.sqrt ((H * Real.log A + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K)))
    p.M hC1 hS' hA' hH' hK' hd' hdK hι rfl rfl rfl rfl rfl rfl
  have hηpos : 0 < p.eta := by
    have : p.theta = C ^ 2 * p.eta * H ^ 2 * (p.nu + H) * p.iota := rfl
    have hν : 0 < p.nu + H := by
      have : p.nu = 10 * p.iota ^ 2 := rfl
      have : 0 ≤ p.nu := by rw [this]; positivity
      linarith
    by_contra hc; push_neg at hc
    have : p.theta ≤ 0 := by
      rw [this]
      have : 0 ≤ C ^ 2 * H ^ 2 * (p.nu + H) * p.iota := by positivity
      nlinarith
    linarith
  refine ⟨hC1, hι, hηpos, hθ, ⟨hP1.1, ?_⟩, hP2, ?_⟩
  · have : p.c1 = C * p.nu := rfl
    rw [this]; exact hP1.2
  · -- P3
    have h2θ : 2 / p.theta ≤ 6 * (C * S * A * H * K) := by
      have h1 : 2 / p.theta = 2 * (1 / p.theta) := by ring
      have hsq : Real.sqrt (S * A * K) ≤ S * A * K := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : (1 : ℝ) ≤ S * A * K := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hS' hA') hK'
        nlinarith
      have hb1 : C * (1 + dbar) ≤ 2 * (C * S * A * H * K) := by
        have : C * (1 + dbar) ≤ C * (2 * K) := by gcongr; linarith
        have h3 : C * K ≤ C * S * A * H * K := by
          calc C * K = C * K * 1 := by ring
            _ ≤ C * K * (S * A * H) := by gcongr
            _ = C * S * A * H * K := by ring
        linarith
      have hb2 : (S : ℝ) * A * K ≤ C * S * A * H * K := by
        have : (1 : ℝ) ≤ C * H := one_le_mul_of_one_le_of_one_le hC1 hH'
        calc (S : ℝ) * A * K = S * A * K * 1 := by ring
          _ ≤ S * A * K * (C * H) := by gcongr
          _ = C * S * A * H * K := by ring
      rw [h1]; linarith
    have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hlog : Real.log (2 / p.theta) ≤ Real.log 6 + Real.log (C * S * A * H * K / δ) := by
      calc Real.log (2 / p.theta) ≤ Real.log (6 * (C * S * A * H * K)) :=
            Real.log_le_log (by positivity) h2θ
        _ = Real.log 6 + Real.log (C * S * A * H * K) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log 6 + Real.log (C * S * A * H * K / δ) := by
            gcongr
    rw [Real.logb, div_le_iff₀ (by linarith)]
    show Real.log (2 / p.theta) ≤ 2 * Real.log (C * S * A * H * K / δ) * Real.log 2
    have h6 := log6_lt
    nlinarith

end IntroDelayAMDP.A2Aux

open IntroDelayAMDP IntroDelayAMDP.A2Aux in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ S A H K dbar : ℕ, 1 ≤ S → 1 ≤ A → 1 ≤ H → 1 ≤ K → dbar ≤ K →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      let p := tabParams C dbar S A H K δ
      (p.theta ≤ 1 / C ∧ p.c1 * p.eta * (H : ℝ) ^ 3 ≤ (H : ℝ) * p.theta) ∧
        ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 * (p.nu + 2 * H) ≤ 1 / 2 ∧
        Real.logb 2 (2 / p.theta) ≤ p.iota := by
  refine ⟨Real.exp 10, fun C hC S A H K dbar hS hA hH hK hd δ hδ hδ1 => ?_⟩
  obtain ⟨hC1, -, -, -, hP1, hP2, hP3⟩ := params C hC S A H K dbar hS hA hH hK hd δ hδ hδ1
  refine ⟨hP1, hP2.trans ?_, hP3⟩
  have hC10 : 10 ≤ C := le_trans (by have := Real.add_one_le_exp 10; linarith) hC
  have h1 : 8 / C ^ 2 ≤ 8 / 100 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have h2 : 4 / C ^ 3 ≤ 4 / 1000 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (10:ℝ) ^ 3 ≤ C ^ 3 := by gcongr
    linarith
  linarith

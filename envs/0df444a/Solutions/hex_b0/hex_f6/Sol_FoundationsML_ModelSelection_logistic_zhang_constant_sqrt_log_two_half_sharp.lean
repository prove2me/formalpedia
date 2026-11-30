-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_zhang_constant_sqrt_log_two_half_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:30.087424+00:00
-- url     : https://prove2.me/submissions/bf7d5d6d-a0e9-426c-b51a-bf276b762521

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Theorems.hex_90.hex_e0.Thm_FoundationsML_ModelSelection_binEntropy_le_log_two_sub_sq
import Theorems.hex_0a.hex_1e.Thm_FoundationsML_ModelSelection_logistic_phi_loss_pointwise_min

open FoundationsML.ModelSelection

theorem solution :
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u ≤
        PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x v) →
      |BayesScore η x| ^ (2 : ℝ) ≤ Real.sqrt (Real.log 2 / 2) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x 0 -
          PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u)) ∧
    (∀ c : ℝ, 0 ≤ c → c < Real.sqrt (Real.log 2 / 2) → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () v) ∧
      c ^ (2 : ℝ) *
        (PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq2 : Real.sqrt (Real.log 2 / 2) ^ (2 : ℝ) = Real.log 2 / 2 := by
    rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
  have e0 : Real.logb 2 (1 + 1) = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · intro X η x hη u hmin
    obtain ⟨h0, h1⟩ := hη
    have hmono : ∀ a b : ℝ, a < b → Real.logb 2 (1 + Real.exp a) < Real.logb 2 (1 + Real.exp b) :=
      fun a b hab => Real.logb_lt_logb (by norm_num) (by positivity)
        (by have := Real.exp_lt_exp.2 hab; linarith)
    simp only [PhiLossPointwise, BayesScore] at hmin ⊢
    rw [hsq2, Real.rpow_two, sq_abs]
    simp only [neg_zero, Real.exp_zero]
    set a := η x
    rcases eq_or_lt_of_le h0 with ha | ha
    · exfalso
      have := hmin (u - 1)
      rw [← ha] at this
      have := hmono (u - 1) u (by linarith)
      linarith
    rcases eq_or_lt_of_le h1 with hb | hb
    · exfalso
      have := hmin (u + 1)
      rw [hb] at this
      have := hmono (-(u + 1)) (-u) (by linarith)
      linarith
    have hb' : 0 < 1 - a := by linarith
    have hv := hmin (Real.log a - Real.log (1 - a))
    have e1 : 1 + Real.exp (Real.log a - Real.log (1 - a)) = (1 - a)⁻¹ := by
      rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb']; field_simp; ring
    have e2 : 1 + Real.exp (-(Real.log a - Real.log (1 - a))) = a⁻¹ := by
      rw [neg_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb']; field_simp; ring
    rw [e1, e2] at hv
    have eH : a * Real.logb 2 a⁻¹ + (1 - a) * Real.logb 2 (1 - a)⁻¹ =
        Real.binEntropy a / Real.log 2 := by
      simp only [Real.logb, Real.binEntropy]; field_simp
    rw [eH] at hv
    have hent := binEntropy_le_log_two_sub_sq a ⟨h0, h1⟩
    rw [e0]
    have hq : Real.binEntropy a / Real.log 2 ≤ 1 - 2 * (a - 1 / 2) ^ 2 / Real.log 2 := by
      rw [div_le_iff₀ hl2, sub_mul, div_mul_cancel₀ _ hl2.ne']; linarith
    have hq3 : Real.log 2 / 2 * (2 * (a - 1 / 2) ^ 2 / Real.log 2) = (a - 1 / 2) ^ 2 := by
      field_simp
    have : 2 * (a - 1 / 2) ^ 2 / Real.log 2 ≤ 1 * 1 * 1 - (a * Real.logb 2 (1 + 1) +
        (1 - a) * Real.logb 2 (1 + 1)) + 1 - 1 + (1 - (a * Real.logb 2 a⁻¹ +
          (1 - a) * Real.logb 2 (1 - a)⁻¹)) - (1 - (a + (1 - a))) - 0 := by
      rw [e0, eH]; linarith
    nlinarith
  · intro c hc0 hc
    -- elementary logarithm inequalities
    have I1 : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
      let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
      have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (x ^ 3 / (1 + x)) x := by
        intro x hx
        have h1 : (1 + x) ≠ 0 := by linarith
        have := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id x).const_add 1).log h1))
        have e : (1 - (2:ℕ) * x ^ (2 - 1) / 2 + (3:ℕ) * x ^ (3 - 1) / 3 - 1 / (1 + id x) : ℝ) =
            x ^ 3 / (1 + x) := by
          simp only [id, Nat.cast_ofNat]
          field_simp
          ring
        rw [e] at this
        exact this
      have hcont : ContinuousOn g (Set.Ici 0) :=
        fun x hx => (hd x hx).continuousAt.continuousWithinAt
      have hmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
          (fun x hx => (hd x (le_of_lt (by simpa using hx))).hasDerivWithinAt) ?_
        intro x hx
        have : 0 < x := by simpa using hx
        positivity
      intro x hx
      have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      simp [g] at this
      linarith
    have I2 : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
      intro x h0 h1
      have hs := Real.hasSum_pow_div_log_of_abs_lt_one
        (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1)
      have := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) hs
      simp [Finset.sum_range_succ] at this
      linarith
    -- choice of η₀ = 1/2 + t
    have hc2 : c ^ 2 < Real.log 2 / 2 := by
      have := pow_lt_pow_left₀ hc hc0 two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    set δ := Real.log 2 - 2 * c ^ 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set t : ℝ := min (1 / 4) (Real.sqrt (3 * δ / (32 * (c ^ 2 + 1)))) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have ht1 : t ≤ 1 / 4 := min_le_left _ _
    have ht2 : t ^ 2 ≤ 3 * δ / (32 * (c ^ 2 + 1)) := by
      have h := min_le_right (1 / 4 : ℝ) (Real.sqrt (3 * δ / (32 * (c ^ 2 + 1))))
      rw [← ht] at h
      calc t ^ 2 ≤ Real.sqrt (3 * δ / (32 * (c ^ 2 + 1))) ^ 2 :=
            pow_le_pow_left₀ ht0.le h 2
        _ = _ := Real.sq_sqrt (by positivity)
    set η₀ : ℝ := 1 / 2 + t with hη
    have hη0 : 0 < η₀ := by linarith
    have hη1 : η₀ < 1 := by linarith
    clear_value η₀ t δ
    obtain ⟨hlow, hval⟩ := logistic_phi_loss_pointwise_min η₀ hη0.le hη1.le
    have hval' := hval hη0 hη1
    refine ⟨η₀, ⟨hη0.le, hη1.le⟩, Real.log (η₀ / (1 - η₀)), ?_, ?_⟩
    · intro v
      simp only [PhiLossPointwise]
      rw [hval']; exact hlow v
    · simp only [PhiLossPointwise, BayesScore]
      rw [hval', Real.rpow_two, Real.rpow_two, sq_abs]
      simp only [neg_zero, Real.exp_zero]
      rw [e0]
      have hη2 : η₀ - 1 / 2 = t := by rw [hη]; ring
      rw [hη2]
      -- 1 - H₂(η₀) ≤ (2 t² + 16 t⁴ / 3) / log 2
      have hx0 : 0 ≤ 2 * t := by linarith
      have hx1 : 2 * t < 1 := by linarith
      have l1 : Real.log η₀ = Real.log (1 + 2 * t) - Real.log 2 := by
        rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; rw [hη]; ring
      have l2 : Real.log (1 - η₀) = Real.log (1 - 2 * t) - Real.log 2 := by
        rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; rw [hη]; ring
      have j1 := I1 (2 * t) hx0
      have j2 := I2 (2 * t) hx0 hx1
      have hN : η₀ * Real.log (1 + 2 * t) + (1 - η₀) * Real.log (1 - 2 * t) ≤
          2 * t ^ 2 + 16 * t ^ 4 / 3 := by
        have m1 := mul_le_mul_of_nonneg_left j1 hη0.le
        have m2 := mul_le_mul_of_nonneg_left j2 (by linarith : (0 : ℝ) ≤ 1 - η₀)
        have : η₀ * (2 * t - (2 * t) ^ 2 / 2 + (2 * t) ^ 3 / 3) +
            (1 - η₀) * (-(2 * t) - (2 * t) ^ 2 / 2 - (2 * t) ^ 3 / 3) =
            2 * t ^ 2 + 16 * t ^ 4 / 3 := by rw [hη]; ring
        linarith
      have eL : 1 * 1 - (-(η₀ * Real.logb 2 η₀) - (1 - η₀) * Real.logb 2 (1 - η₀)) =
          (η₀ * Real.log (1 + 2 * t) + (1 - η₀) * Real.log (1 - 2 * t)) / Real.log 2 := by
        simp only [Real.logb]
        rw [l1, l2]
        field_simp
        ring
      have eL' : η₀ * 1 + (1 - η₀) * 1 -
          (-(η₀ * Real.logb 2 η₀) - (1 - η₀) * Real.logb 2 (1 - η₀)) =
          (η₀ * Real.log (1 + 2 * t) + (1 - η₀) * Real.log (1 - 2 * t)) / Real.log 2 := by
        rw [← eL]; ring
      rw [eL']
      rw [mul_div_assoc', div_lt_iff₀ hl2]
      have hN' := mul_le_mul_of_nonneg_left hN (sq_nonneg c)
      have key : c ^ 2 * (2 * t ^ 2 + 16 * t ^ 4 / 3) < t ^ 2 * Real.log 2 := by
        have hcδ : c ^ 2 * (16 * t ^ 2 / 3) < δ := by
          have : c ^ 2 * (16 * t ^ 2 / 3) ≤ c ^ 2 * (16 / 3 * (3 * δ / (32 * (c ^ 2 + 1)))) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg c); linarith
          have h2 : c ^ 2 * (16 / 3 * (3 * δ / (32 * (c ^ 2 + 1)))) =
              δ * (c ^ 2 / (2 * (c ^ 2 + 1))) := by field_simp; ring
          have h3 : c ^ 2 / (2 * (c ^ 2 + 1)) < 1 := by
            rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg c]
          nlinarith
        have htp : 0 < t ^ 2 := by positivity
        have : c ^ 2 * (2 * t ^ 2 + 16 * t ^ 4 / 3) = t ^ 2 * (2 * c ^ 2 + c ^ 2 * (16 * t ^ 2 / 3)) := by
          ring
        rw [this]
        have h4 : 2 * c ^ 2 + c ^ 2 * (16 * t ^ 2 / 3) < Real.log 2 := by linarith
        exact mul_lt_mul_of_pos_left h4 htp
      linarith

-- Prove2me | solution 1 for OnlineListLabeling.lemma2_logSteps
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T21:35:06.907248+00:00
-- url     : https://prove2.me/submissions/5337990b-4b43-46a8-8c2f-8da8a3153284

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

open OnlineListLabeling

private theorem unitWalkInterior (δ : ℝ) (choose : Choices)
    (hδ : δ ≤ 1 / 2) (hc : BoundedChoices δ choose) :
    ∀ i (path : Fin i → Bool), |zenoWalk 0 1 choose i path| < 1 := by
  intro i
  induction i with
  | zero =>
      intro path
      norm_num [zenoWalk]
  | succ i ih =>
      intro path
      let past : Fin i → Bool := fun j => path j.castSucc
      let z := zenoWalk 0 1 choose i past
      let jump := (1 - |z|) * choose i past
      have hz : |z| < 1 := ih past
      have hroom : 0 < 1 - |z| := sub_pos.mpr hz
      have hq := hc i past
      have hj : 0 ≤ jump := mul_nonneg hroom.le hq.1
      have hjlt : jump < 1 - |z| := by
        calc
          jump < (1 - |z|) * 1 :=
            mul_lt_mul_of_pos_left (by linarith [hq.2]) hroom
          _ = 1 - |z| := mul_one _
      rw [zenoWalk]
      simp only [margin, sub_zero]
      change |if path (Fin.last i) then z + jump else z - jump| < 1
      have hsum : |z| + |jump| < 1 := by rw [abs_of_nonneg hj]; linarith
      split_ifs
      · exact (abs_add_le z jump).trans_lt hsum
      · rw [sub_eq_add_neg]
        exact (abs_add_le z (-jump)).trans_lt (by simpa only [abs_neg] using hsum)

private theorem negLogOneMinus {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x := by
  have hp : 0 < 1 - x := by linarith
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith)), ?_⟩
  rw [← Real.log_inv]
  calc
    Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    _ = x / (1 - x) := by field_simp; ring
    _ ≤ 2 * x := (div_le_iff₀ hp).2 (by
      nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)])

private theorem unitStep (choose : Choices) {i : ℕ} (past : Fin i → Bool) (b : Bool) :
    let z := zenoWalk 0 1 choose i past
    let jump := (1 - |z|) * choose i past
    zenoWalk 0 1 choose (i + 1) (extendPath past b) =
      if b then z + jump else z - jump := by
  simp [zenoWalk, extendPath, margin]

theorem solution :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
        ∀ (choose : Choices), BoundedChoices δ choose →
          ∀ (i : ℕ) (past : Fin i → Bool) (sign : Bool),
            let increment := fun b =>
              logDistance (zenoWalk 0 1 choose (i + 1) (extendPath past b)) -
                logDistance (zenoWalk 0 1 choose i past)
            |increment sign| ≤ C₁ * δ ∧ |mean increment| ≤ C₂ * δ ^ 2 := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  intro δ hδpos hδ choose hc i past sign
  let z := zenoWalk 0 1 choose i past
  let jump := (1 - |z|) * choose i past
  let x := jump / (1 - z)
  let increment := fun b =>
    logDistance (zenoWalk 0 1 choose (i + 1) (extendPath past b)) - logDistance z
  change |increment sign| ≤ 2 * δ ∧ |mean increment| ≤ 1 * δ ^ 2
  have hz : |z| < 1 := unitWalkInterior δ choose hδ hc i past
  have hp : 0 < 1 - z := sub_pos.mpr ((le_abs_self z).trans_lt hz)
  have hq := hc i past
  have hroom : 0 ≤ 1 - |z| := by linarith
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hroom hq.1) hp.le
  have hxδ : x ≤ δ := (div_le_iff₀ hp).2 (by
    calc
      jump ≤ (1 - |z|) * δ := mul_le_mul_of_nonneg_left hq.2 hroom
      _ ≤ (1 - z) * δ :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (le_abs_self z) 1) hδpos.le
      _ = δ * (1 - z) := mul_comm _ _)
  have hhalf := hxδ.trans hδ
  have hjump : jump = (1 - z) * x := by
    dsimp [x]
    field_simp
  have hminus : 1 - (z + jump) = (1 - z) * (1 - x) := by
    rw [hjump]
    ring
  have hplus : 1 - (z - jump) = (1 - z) * (1 + x) := by
    rw [hjump]
    ring
  have htrue : increment true = -Real.log (1 - x) := by
    simp only [increment, unitStep, if_true, logDistance, one_div, Real.log_inv]
    change -Real.log (1 - (z + jump)) - -Real.log (1 - z) = -Real.log (1 - x)
    rw [hminus, Real.log_mul hp.ne' (by linarith : 1 - x ≠ 0)]
    ring
  have hfalse : increment false = -Real.log (1 + x) := by
    simp only [increment, unitStep, Bool.false_eq_true, ↓reduceIte, logDistance,
      one_div, Real.log_inv]
    change -Real.log (1 - (z - jump)) - -Real.log (1 - z) = -Real.log (1 + x)
    rw [hplus, Real.log_mul hp.ne' (by linarith : 1 + x ≠ 0)]
    ring
  constructor
  · cases sign
    · rw [hfalse, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + x))]
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
      linarith
    · rw [htrue, abs_of_nonneg (negLogOneMinus hx hhalf).1]
      exact (negLogOneMinus hx hhalf).2.trans (by linarith)
  · have hmean : mean increment = -Real.log (1 - x ^ 2) / 2 := by
      unfold mean
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_pair (by decide), Fintype.card_bool, htrue, hfalse]
      push_cast
      rw [← neg_add, ← Real.log_mul (by linarith : 1 - x ≠ 0) (by linarith : 1 + x ≠ 0)]
      rw [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
    have hsq : x ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hx hxδ 2
    have hsqhalf : x ^ 2 ≤ 1 / 2 := by
      calc
        x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hx hhalf 2
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨hnonneg, hbound⟩ := negLogOneMinus (sq_nonneg x) hsqhalf
    rw [hmean, abs_of_nonneg (div_nonneg hnonneg (by norm_num))]
    linarith

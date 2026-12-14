-- Prove2me | solution 1 for AdvanceSales.Pricing.proposition_21
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:50.299354+00:00
-- url     : https://prove2.me/submissions/01567298-81cb-4a8b-a89f-f7f9f2df7280

import Mathlib
import Definitions.hex_9b.hex_2c.Def_AdvanceSales_Pricing_Setting

open AdvanceSales.Pricing

private lemma Wk_identity (k : ℝ) (hk : 0 < k) :
    Wk k = -(k + 1) * Real.exp (-(Wk k + k + 1)) := by
  have hlo : -1 * Real.exp (-1) ≤ -(k + 1) * Real.exp (-(k + 1)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp k)
      (Real.exp_pos (-(k + 1))).le
    rw [← Real.exp_add, show k + -(k + 1) = -1 by ring] at h
    linarith only [h]
  have hhi : -(k + 1) * Real.exp (-(k + 1)) ≤ 0 * Real.exp 0 := by
    rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hex : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = -(k + 1) * Real.exp (-(k + 1)) := by
    have hc : Continuous (fun w : ℝ => w * Real.exp w) :=
      continuous_id.mul Real.continuous_exp
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
      hc.continuousOn (show -(k + 1) * Real.exp (-(k + 1)) ∈
        Set.Icc (-1 * Real.exp (-1)) (0 * Real.exp 0) from ⟨hlo, hhi⟩)
    exact ⟨w, hw.1, he⟩
  have hw : Wk k * Real.exp (Wk k) = -(k + 1) * Real.exp (-(k + 1)) := by
    unfold Wk lambertW
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  apply mul_right_cancel₀ (Real.exp_pos (Wk k)).ne'
  rw [hw, mul_assoc, ← Real.exp_add, show -(Wk k + k + 1) + Wk k = -(k + 1) by ring]

theorem solution (v k : ℝ) (hk : 0 < k) (hv : 1 < v) :
    (1 ≤ v - k → pi4 v k < pi2 v) ∧
    pi3 v k ≤ pi2 v ∧
    (v ≠ Real.exp (Wk k + k + 1) → pi3 v k < pi2 v) := by
  have hv0 : 0 < v := zero_lt_one.trans hv
  constructor
  · intro h
    have hp : 0 < v - k := zero_lt_one.trans_le h
    have hlt : 1 < v / (v - k) := (one_lt_div hp).2 (sub_lt_self v hk)
    have hle : v / (v - k) ≤ k + 1 := by
      apply (div_le_iff₀ hp).2
      linear_combination mul_le_mul_of_nonneg_left h hk.le
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hv0 hp) hlt.ne'
    rw [Real.log_div hv0.ne' hp.ne'] at hlog
    unfold pi4 pi2
    linarith only [hle, hlog]
  · let t := Real.log v + -(Wk k + k + 1)
    have hgap : pi2 v - pi3 v k = Real.exp t - (t + 1) := by
      unfold pi2 pi3 t
      rw [Real.exp_add, Real.exp_log hv0]
      linear_combination -Wk_identity k hk
    constructor
    · linarith only [hgap, Real.add_one_le_exp t]
    · intro hne
      have ht : t ≠ 0 := by
        intro he
        apply hne
        have hlog : Real.log v = Wk k + k + 1 := by
          unfold t at he
          linarith only [he]
        rw [← hlog, Real.exp_log hv0]
      linarith only [hgap, Real.add_one_lt_exp ht]

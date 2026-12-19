-- Prove2me | solution 1 for DeliberationMatching.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:09.714591+00:00
-- url     : https://prove2.me/submissions/c73e7283-3b32-45ca-94e9-85c41e1873d4

import Mathlib
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

open DeliberationMatching

private lemma weight_pos : 0 < wStar := by
  unfold wStar
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma half (a W : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ W)
    (he : (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar) :
    a + W = 1 / 2 := by
  have hp := weight_pos
  have hq : wStar ≤ 1 := by
    unfold wStar
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hm : 0 ≤ min a (1 - a) := le_min ha (by linarith)
  have hl : 1 - lamStar = wStar / 2 := by unfold lamStar wStar; ring
  have hs : wStar ^ 2 = 2 - 2 * wStar := by
    unfold wStar
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hl, div_eq_iff (by positivity : 1 + wStar * min a (1 - a) ≠ 0)] at he
  have h : a + wStar * W = wStar / 2 + (1 - wStar) * min a (1 - a) := by
    linarith [congrArg (fun x : ℝ => x * min a (1 - a)) hs]
  have hle : a + W ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left (min_le_left a (1 - a)) (sub_nonneg.mpr hq)]
  rw [min_eq_left (by linarith : a ≤ 1 - a)] at h
  apply mul_left_cancel₀ hp.ne'
  linarith

private lemma otherHalf (c V : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hv : V ≤ min c (1 - c))
    (he : (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar) :
    (1 - c) + (min c (1 - c) - V) = 1 / 2 := by
  have hp := weight_pos
  have hm : 0 ≤ min c (1 - c) := le_min hc (by linarith)
  have hd : 1 + wStar * min c (1 - c) ≠ 0 := by positivity
  apply half _ _ (by linarith) (by linarith) (by linarith)
  rw [sub_sub_cancel, min_comm (1 - c), div_eq_iff hd]
  rw [div_eq_iff hd] at he
  linarith

theorem solution :
    (∀ a W : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ W → W ≤ min a (1 - a) →
      (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar → 1 / 4 ≤ a ∧ a ≤ 1 / 2) ∧
    (∀ c V : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ V → V ≤ min c (1 - c) →
      (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar → 1 / 2 ≤ c ∧ c ≤ 3 / 4) ∧
    (∀ a W c V : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ W → W ≤ min a (1 - a) →
      0 ≤ c → c ≤ 1 → 0 ≤ V → V ≤ min c (1 - c) →
      (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar →
      (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar →
      a ≤ 1 - a ∧ 1 - c ≤ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a W ha ha' hw hw' he
    have := half a W ha ha' hw he
    constructor <;> linarith [min_le_left a (1 - a)]
  · intro c V hc hc' hv hv' he
    have := otherHalf c V hc hc' hv' he
    constructor <;> linarith [min_le_right c (1 - c)]
  · intro a W c V ha ha' hw hw' hc hc' hv hv' he hf
    exact ⟨by linarith [half a W ha ha' hw he], by linarith [otherHalf c V hc hc' hv' hf]⟩

-- Prove2me | solution 1 for Kyprianou.Ch09.Games.lowPutAnalyticV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:51:17.08868+00:00
-- url     : https://prove2.me/submissions/96300306-81bf-4145-bd61-528c8f260a6c

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open MeasureTheory Set
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The analytic low-penalty candidate is the raised floor of a shifted
ordinary put, with the correct boundaries and both exercise obstacles. -/
theorem solution (K p r z δ : ℝ) (ψ W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hz : z < Real.log K) (hW : IsScale ψ 0 W)
    (hP : gamePenaltyAt K r z W = δ)
    (hA : Antitone (fun x => putGameCandidate K r z x W)) :
    let Kz := Real.exp z * r/p
    let U := fun x => putGameCandidate Kz r (gameLowerBarrier Kz p r) x W
    let V := fun x => putLowPenaltyValue K r z δ x W
    0 < Kz ∧ gameLowerBarrier Kz p r = z ∧
    (∀ x, putGameCandidate K r z x W = K-Kz+U x) ∧
    (∀ x, V x = max (K-Kz+U x) δ) ∧
    (∀ x, putGain K x ≤ V x ∧ V x ≤ putGain K x+δ) ∧
    (∀ x, x ≤ z → V x = putGain K x) ∧
    (∀ x, x ≤ Real.log K → V x = K-Kz+U x) ∧
    (∀ x, Real.log K ≤ x → V x = putGain K x+δ) := by
  intro Kz U V
  have hKz : 0 < Kz := div_pos (mul_pos (Real.exp_pos _) hr) hp
  have hZ : gameLowerBarrier Kz p r = z := by
    have he : Kz*p/r = Real.exp z := by
      dsimp [Kz]
      field_simp
    change Real.log (Kz*p/r) = z
    rw [he,Real.log_exp]
  let f := fun y : ℝ => Real.exp (-y)*W y
  let J := fun a : ℝ => ∫ y in (0:ℝ)..a, f y
  let v := fun x => putGameCandidate K r z x W
  let k := Real.log K
  have hShift (x : ℝ) : v x = K-Kz+U x := by
    change K-Real.exp x+r*Real.exp x*J (x-z) =
      K-Kz+(Kz-Real.exp x+r*Real.exp x*J (x-gameLowerBarrier Kz p r))
    rw [hZ]
    ring
  have hAt : v k = δ := by
    change K-Real.exp (Real.log K)+r*Real.exp (Real.log K)*J (k-z) = δ
    rw [Real.exp_log hK]
    change K * r * J (k-z) = δ at hP
    nlinarith [hP]
  have hF (t : ℝ) : 0 ≤ f t := by
    rcases lt_or_ge t 0 with h|h
    · simp [f,hW.1 _ h]
    · exact mul_nonneg (Real.exp_nonneg _) (hW.2.1 _ h)
  have hJ0 (b : ℝ) (hb : b ≤ 0) : J b = 0 := by
    unfold J
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo]
    have he : (∫ t in Ioo b (0:ℝ), f t) = ∫ _t in Ioo b (0:ℝ), (0:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change Real.exp (-t)*W t = 0
      rw [hW.1 _ ht.2,mul_zero]
    rw [he,integral_zero,neg_zero]
  have hJpos (b : ℝ) : 0 ≤ J b := by
    rcases le_or_gt b 0 with h|h
    · rw [hJ0 b h]
    · exact intervalIntegral.integral_nonneg_of_forall h.le hF
  have hJmono (a b : ℝ) (hab : a ≤ b) : J a ≤ J b := by
    rcases le_or_gt a 0 with ha|ha
    · rw [hJ0 a ha]
      exact hJpos b
    have hC : ContinuousOn f (Ici (0 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul hW.2.2.1
    have h01 : IntervalIntegrable f volume 0 a :=
      (hC.mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc ha.le
    have h12 : IntervalIntegrable f volume a b :=
      (hC.mono (fun _ hy => ha.le.trans hy.1)).intervalIntegrable_of_Icc hab
    unfold J
    rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hab hF)
  have hGlo (x : ℝ) (hx : x ≤ k) : putGain K x = K-Real.exp x :=
    max_eq_left (sub_nonneg.mpr ((Real.exp_log hK) ▸ Real.exp_le_exp.mpr hx))
  have hGhi (x : ℝ) (hx : k ≤ x) : putGain K x = 0 :=
    max_eq_right (sub_nonpos.mpr ((Real.exp_log hK) ▸ Real.exp_le_exp.mpr hx))
  have hVlow (x : ℝ) (hx : x ≤ k) : V x = v x := by
    rcases lt_or_eq_of_le hx with h|h
    · exact if_pos h
    · subst x
      rw [hAt]
      exact if_neg (lt_irrefl k)
  have hVhigh (x : ℝ) (hx : k ≤ x) : V x = δ := if_neg (not_lt_of_ge hx)
  refine ⟨hKz,hZ,hShift,?_,?_,?_,?_,?_⟩
  · intro x
    rw [←hShift]
    rcases le_or_gt x k with h|h
    · rw [hVlow x h,max_eq_left (hAt ▸ hA h)]
    · rw [hVhigh x h.le,max_eq_right (hAt ▸ hA h.le)]
  · intro x
    rcases le_or_gt x k with h|h
    · rw [hVlow x h,hGlo x h]
      have hMul : r* Real.exp x*J (x-z) ≤ δ := by
        have hh1 := mul_le_mul_of_nonneg_left (hJmono (x-z) (k-z) (sub_le_sub_right h _))
          (mul_nonneg hr.le (Real.exp_nonneg x))
        have hh2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (hJpos (k-z))
        rw [show δ = K*r*J (k-z) from hP.symm]
        rw [←Real.exp_log hK, show Real.log K = k from rfl]
        nlinarith
      change K-Real.exp x ≤ K-Real.exp x + r*Real.exp x*J (x-z) ∧
        K-Real.exp x + r*Real.exp x*J (x-z) ≤ K-Real.exp x + δ
      exact ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr.le (Real.exp_nonneg _)) (hJpos _)),
        add_le_add_right hMul _⟩
    · rw [hVhigh x h.le,hGhi x h.le,zero_add]
      exact ⟨hδ,le_rfl⟩
  · intro x hx
    rw [hVlow x (hx.trans hz.le),hGlo x (hx.trans hz.le)]
    change K-Real.exp x + r*Real.exp x*J (x-z) = K-Real.exp x
    rw [hJ0 _ (sub_nonpos.mpr hx),mul_zero,add_zero]
  · intro x hx
    rw [hVlow x hx,hShift]
  · intro x hx
    rw [hVhigh x hx,hGhi x hx,zero_add]

-- Prove2me | solution 1 for AIWorkflow.ces_representation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:51:34.505491+00:00
-- url     : https://prove2.me/submissions/ecdf98ed-c9cb-4275-ac46-e8822c06cf00

import Mathlib
import Definitions.hex_12.hex_5f.Def_AIWorkflow_CESSetting

open AIWorkflow

open MeasureTheory Set

private theorem tailIntegral {u : ℝ} (hu : u < 1) {F f : ℝ → ℝ}
    (hc : ContinuousOn F (Icc u 1)) (h1 : F 1 = 0)
    (hd : ∀ x ∈ Ioo u 1, HasDerivAt F (-f x) x) (hn : ∀ x ∈ Ioo u 1, 0 ≤ f x) :
    (∫ x in Icc u 1, f x) = F u := by
  have cd := hc.neg
  have dd : ∀ x ∈ Ioo u 1, HasDerivAt (-F) (f x) x := fun x hx => by
    simpa only [neg_neg] using (hd x hx).neg
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg cd dd hn
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le cd dd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr hi)]
  simp [h1]

private theorem evalTails {u a b c : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a * b = 1 - a) :
    let f := fun x : ℝ => (a * b) * c * x ^ (a - 1) * (1 - x ^ a) ^ (b - 1)
    let y := fun x : ℝ => c * (1 - x ^ a) ^ b
    (∫ x in Icc u 1, f x) = y u ∧ (∫ x in Icc u 1, f x / x) = u ^ (a - 1) * y u := by
  intro f y
  have e (x) (hx : x ∈ Ioo u 1) : 0 < 1 - x ^ a :=
    sub_pos.mpr (Real.rpow_lt_one (hu.1.trans hx.1).le hx.2 ha)
  have nn (x) (hx : x ∈ Ioo u 1) : 0 ≤ f x := by
    have := e x hx
    have := hu.1.trans hx.1
    unfold f
    positivity
  have yc : ContinuousOn y (Icc u 1) := by
    exact (continuous_const.mul ((continuous_const.sub (Real.continuous_rpow_const ha.le)).rpow_const
      (fun _ => Or.inr hb.le))).continuousOn
  have y1 : y 1 = 0 := by simp [y, Real.zero_rpow hb.ne']
  have yd (x) (hx : x ∈ Ioo u 1) : HasDerivAt y (-f x) x := by
    have xp := hu.1.trans hx.1
    have d := (((Real.hasDerivAt_rpow_const (p := a) (.inl xp.ne')).const_sub 1).rpow_const
      (p := b) (Or.inl (e x hx).ne')).const_mul c
    unfold f
    convert! d using 1
    ring
  refine ⟨tailIntegral hu.2 yc y1 yd nn, ?_⟩
  apply tailIntegral (F := fun x => x ^ (a - 1) * y x) hu.2
  · exact (continuousOn_id.rpow_const (fun x hx => Or.inl (hu.1.trans_le hx.1).ne')).mul yc
  · simp [y1]
  · intro x hx
    have xp := hu.1.trans hx.1
    have d := (Real.hasDerivAt_rpow_const (p := a - 1) (.inl xp.ne')).mul (yd x hx)
    convert! d using 1
    unfold y f
    rw [Real.rpow_sub_one xp.ne' (a - 1), Real.rpow_sub_one xp.ne' a,
      Real.rpow_sub_one (e x hx).ne' b, hab]
    field_simp [(e x hx).ne']
    <;> ring
  · exact fun x hx => div_nonneg (nn x hx) (hu.1.trans hx.1).le

theorem solution (S : CESSetting) :
    1 / (1 - S.rho) < 1 ∧
    ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      OnAggregationLocus S (aggregateAI S u) (aggregateManual S u) (aggregateCapital S u) ∧
      aggregateOutput S u =
        cesOutput S (aggregateAI S u) (aggregateManual S u) (aggregateCapital S u) := by
  have hr := S.rho_neg
  have h1 : S.rho - 1 < 0 := by linarith
  refine ⟨(div_lt_iff₀ (by linarith : 0 < 1 - S.rho)).mpr (by linarith), ?_⟩
  intro u hu
  refine ⟨⟨u, hu, rfl, rfl, rfl⟩, ?_⟩
  let a := S.rho / (S.rho - 1)
  let b := -1 / S.rho
  let D := S.thetaA * S.tauA ^ S.rho
  let R := 1 - S.thetaA - S.thetaM
  let c := (R / D) ^ (1 / S.rho)
  have ha : 0 < a := div_pos_of_neg_of_neg hr h1
  have hb : 0 < b := div_pos_of_neg_of_neg (by norm_num) hr
  have hd : 0 < D := mul_pos S.thetaA_pos (Real.rpow_pos_of_pos S.tauA_pos _)
  have hR : 0 < R := by unfold R; linarith [S.weights_lt_one]
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hR hd) _
  have hab : a * b = 1 - a := by unfold a b; field_simp [hr.ne, h1.ne] <;> ring
  have e1 : 1 / (1 - S.rho) = a * b := by
    rw [hab, ← neg_sub S.rho 1]; unfold a; field_simp [h1.ne] <;> ring
  have e2 : 1 / (S.rho - 1) = a - 1 := by unfold a; field_simp [h1.ne] <;> ring
  have e3 : -(1 + S.rho) / S.rho = b - 1 := by unfold b; field_simp [hr.ne] <;> ring
  have dens : qualityDensity S = fun x : ℝ => (a * b) * c * x ^ (a - 1) * (1 - x ^ a) ^ (b - 1) := by
    funext x
    unfold qualityDensity
    rw [e1, e2, e3]
    rfl
  let y := c * (1 - u ^ a) ^ b
  have hp : 0 < 1 - u ^ a := sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 ha)
  have hy : 0 < y := mul_pos hc (Real.rpow_pos_of_pos hp _)
  have yt : aggregateOutput S u = y := by
    rw [aggregateOutput, dens]
    exact (evalTails hu ha hb hc hab).1
  have at' : aggregateAI S u = S.tauA * (u ^ (a - 1) * y) := by
    rw [aggregateAI, dens]
    exact congrArg (S.tauA * ·) (evalTails hu ha hb hc hab).2
  have yr : y ^ S.rho = R / D / (1 - u ^ a) := by
    unfold y c
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hp.le _),
      ← Real.rpow_mul (div_pos hR hd).le, ← Real.rpow_mul hp.le,
      one_div_mul_cancel hr.ne, show b * S.rho = -1 by exact div_mul_cancel₀ _ hr.ne,
      Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv (R / D)]
  have ar : (a - 1) * S.rho = a := by unfold a; field_simp [h1.ne] <;> ring
  have key : D * (1 - u ^ a) * y ^ S.rho = R := by rw [yr]; field_simp
  have restr : D + S.thetaM * S.tauM ^ S.rho = 1 := S.restriction_C12
  have eq : S.thetaA * (S.tauA * (u ^ (a - 1) * y)) ^ S.rho +
      S.thetaM * (S.tauM * y) ^ S.rho + R * (1:ℝ) ^ S.rho = y ^ S.rho := by
    rw [Real.mul_rpow S.tauA_pos.le (mul_nonneg (Real.rpow_nonneg hu.1.le _) hy.le),
      Real.mul_rpow (Real.rpow_nonneg hu.1.le _) hy.le, ← Real.rpow_mul hu.1.le, ar,
      Real.mul_rpow S.tauM_pos.le hy.le, Real.one_rpow]
    unfold D at key restr
    linear_combination y ^ S.rho * restr - key
  rw [cesOutput, at', aggregateManual, yt]
  change y = (_ : ℝ) ^ (1 / S.rho)
  exact (congrArg (fun z : ℝ => z ^ (1 / S.rho)) eq).trans
    (by rw [← Real.rpow_mul hy.le, mul_one_div_cancel hr.ne, Real.rpow_one]) |>.symm

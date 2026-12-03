-- Prove2me | solution 1 for VaccineAMC.Framework.accounting_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:34:47.615967+00:00
-- url     : https://prove2.me/submissions/89509446-6388-46c8-a9bc-6e0f4fdacbc6

import Definitions.hex_60.hex_c6.Def_VaccineAMC_Framework_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
open VaccineAMC.Framework

set_option autoImplicit false

private theorem discounted_Ioi (r f a : ℝ) (hr : 0 < r) :
    discountedFlow r f (Ioi a) = f * (Real.exp (-(r * a)) / r) := by
  unfold discountedFlow
  rw [integral_const_mul]
  congr 1
  simpa only [neg_mul, neg_div_neg_eq] using
    integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) a

private theorem discounted_Ioo (r f T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) :
    discountedFlow r f (Ioo 0 T) = f * ((1 - Real.exp (-(r * T))) / r) := by
  have hint : IntegrableOn (fun t : ℝ => f * Real.exp (-(r * t))) (Ioi 0) := by
    have he := integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) (0 : ℝ)
    change Integrable (fun t : ℝ => f * Real.exp (-(r * t)))
      (volume.restrict (Ioi (0 : ℝ)))
    convert! he.const_mul f using 1 <;> simp only [neg_mul]
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hint hT
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hsplit
  change discountedFlow r f (Ioi 0) - discountedFlow r f (Ioi T) =
    discountedFlow r f (Ioo 0 T) at hsplit
  rw [discounted_Ioi r f 0 hr, discounted_Ioi r f T hr] at hsplit
  simp only [mul_zero, neg_zero, Real.exp_zero] at hsplit
  rw [← hsplit]
  ring

theorem solution (θ : Params) (hS : θ.Standing) (hA1 : Assumption1 θ) (s F : ℝ)
    (hs : 0 < s) (hF : 0 < F) (qA : ℝ) (hTemp : θ.r * F < s * qA) :
    let T := amcLength θ s F qA
    0 < T ∧
    (∫ t in Set.Ioo 0 T, s * qA * Real.exp (-(θ.r * t))) = F ∧
    F = s * qA / θ.r * (1 - Real.exp (-(θ.r * T))) ∧
    (∀ T' : ℝ, 0 < T' →
      (∫ t in Set.Ioo 0 T', s * qA * Real.exp (-(θ.r * t))) = F → T' = T) := by
  dsimp only
  have hr : 0 < θ.r := hS.1
  have hr0 : θ.r ≠ 0 := ne_of_gt hr
  have hrf : 0 < θ.r * F := mul_pos hr hF
  have hsq : 0 < s * qA := lt_trans hrf hTemp
  have hsq0 : s * qA ≠ 0 := ne_of_gt hsq
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hqA0 : qA ≠ 0 := (mul_ne_zero_iff.mp hsq0).2
  have hden : 0 < s * qA - θ.r * F := sub_pos.mpr hTemp
  have hone : 1 < s * qA / (s * qA - θ.r * F) :=
    (one_lt_div hden).mpr (by linarith)
  have hratio : 0 < s * qA / (s * qA - θ.r * F) := lt_trans zero_lt_one hone
  have hT : 0 < amcLength θ s F qA := by
    unfold amcLength
    exact mul_pos (one_div_pos.mpr hr) (Real.log_pos hone)
  have hrt : θ.r * amcLength θ s F qA =
      Real.log (s * qA / (s * qA - θ.r * F)) := by
    unfold amcLength
    field_simp [hr0] <;> ring
  have hexp : Real.exp (-(θ.r * amcLength θ s F qA)) =
      (s * qA - θ.r * F) / (s * qA) := by
    rw [hrt, Real.exp_neg, Real.exp_log hratio, inv_div]
  have hcalc : s * qA * ((1 - Real.exp (-(θ.r * amcLength θ s F qA))) / θ.r) = F := by
    rw [hexp]
    field_simp [hr0, hsq0, hs0, hqA0] <;> ring
  refine ⟨hT, ?_, ?_, ?_⟩
  · change discountedFlow θ.r (s * qA) (Ioo 0 (amcLength θ s F qA)) = F
    rw [discounted_Ioo _ _ _ hr hT.le]
    exact hcalc
  · calc
      F = s * qA * ((1 - Real.exp (-(θ.r * amcLength θ s F qA))) / θ.r) := hcalc.symm
      _ = s * qA / θ.r * (1 - Real.exp (-(θ.r * amcLength θ s F qA))) := by ring
  · intro T' hT' hIntegral
    change discountedFlow θ.r (s * qA) (Ioo 0 T') = F at hIntegral
    rw [discounted_Ioo _ _ _ hr hT'.le] at hIntegral
    have hdiv : (1 - Real.exp (-(θ.r * T'))) / θ.r =
        (1 - Real.exp (-(θ.r * amcLength θ s F qA))) / θ.r :=
      mul_left_cancel₀ hsq0 (hIntegral.trans hcalc.symm)
    have hdiff : 1 - Real.exp (-(θ.r * T')) =
        1 - Real.exp (-(θ.r * amcLength θ s F qA)) :=
      (div_left_inj' hr0).mp hdiv
    have heq : Real.exp (-(θ.r * T')) =
        Real.exp (-(θ.r * amcLength θ s F qA)) := by linarith only [hdiff]
    exact mul_left_cancel₀ hr0 (neg_injective (Real.exp_injective heq))

-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_frozen_reserve_exponential_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:19:08.264717+00:00
-- url     : https://prove2.me/submissions/5c199eb8-34c0-4dda-9e1a-583a4a94dca7

import Theorems.hex_69.hex_27.Thm_LoeffenRenaud2010_Bridges_actual_weighted_conditional_exp_step
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal _root_.Classical
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ℝ) (hθ : 0 ≤ θ)
    (x q : ℝ) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    let V := fun (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ))) * Real.exp (θ*(x+X.X r w-rightLimit D s w))
    let i := fun w => if w ∈ A then V t w-V s w else 0
    let j := fun w => if w ∈ A then V s w *
      (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ θ-q))-1) else 0
    Integrable i P ∧ Integrable j P ∧ (∫ w, i w ∂P) = ∫ w, j w ∂P := by
  classical
  let W := A.indicator (fun w => Real.exp (-θ*rightLimit D s w))
  let F := fun r : ℝ≥0 => fun w => W w*Real.exp (θ*X.X r w)
  let a := fun r : ℝ≥0 => Real.exp (-(q*(r:ℝ)))*Real.exp (θ*x)
  let b := Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ θ-q))-1
  have hD' := dividendStrategy_rightLimit_adapted_rightCont D hD
  have hR : Measurable[𝓕 s] (fun w => rightLimit D s w) := by
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at hD'
    exact hD' s
  have hW : StronglyMeasurable[𝓕 s] W :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hR)).indicator hA).stronglyMeasurable
  have hWb (w : Ω) : ‖W w‖ ≤ 1 := by
    by_cases hw : w ∈ A
    · have hNon : 0 ≤ rightLimit D s w := by
        have hpre := hD.2.1 w (show (0:ℝ≥0) ≤ s from zero_le)
        change D 0 w ≤ D s w at hpre
        rw [hD.1 w] at hpre
        exact hpre.trans (dividendStrategy_le_rightLimit D hD w s)
      rw [show W w = Real.exp (-θ*rightLimit D s w) by simp [W,hw],
        Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) hNon
    · simp [W,hw]
  obtain ⟨ht,hs,hEq⟩ :=
    LoeffenRenaud2010.Bridges.actual_weighted_conditional_exp_step X s t hst θ hθ W hW 1 (ae_of_all _ hWb)
  have he (r : ℝ≥0) (w : Ω) :
      a r*F r w = if w ∈ A then Real.exp (-(q*(r:ℝ))) *
        Real.exp (θ*(x+X.X r w-rightLimit D s w)) else 0 := by
    by_cases hw : w ∈ A
    · simp only [a,F,W,indicator_of_mem hw,if_pos hw]
      rw [show θ*(x+X.X r w-rightLimit D s w)=θ*x+(-θ*rightLimit D s w+θ*X.X r w) by ring,
        Real.exp_add,Real.exp_add]
      ring
    · simp [a,F,W,hw]
  have hi : (fun w => if w ∈ A then
        Real.exp (-(q*(t:ℝ)))*Real.exp (θ*(x+X.X t w-rightLimit D s w))-
        Real.exp (-(q*(s:ℝ)))*Real.exp (θ*(x+X.X s w-rightLimit D s w)) else 0) =
      fun w => a t*F t w-a s*F s w := by
    funext w
    rw [he t w,he s w]
    by_cases hw : w ∈ A <;> simp [hw]
  have hj : (fun w => if w ∈ A then
      (Real.exp (-(q*(s:ℝ)))*Real.exp (θ*(x+X.X s w-rightLimit D s w)))*b else 0) =
        fun w => (a s*b)*F s w := by
    funext w
    rw [show (a s*b)*F s w = (a s*F s w)*b by ring,he s w]
    by_cases hw : w ∈ A <;> simp [hw,mul_comm b]
  dsimp only
  change _ ∧ Integrable (fun w => if w ∈ A then _*b else 0) P ∧ _
  rw [hi]
  change _ ∧ _ ∧ (∫ w, a t*F t w-a s*F s w ∂P) = ∫ w, (if w ∈ A then _*b else 0) ∂P
  rw [hj]
  refine ⟨(ht.const_mul _).sub (hs.const_mul _),hs.const_mul _,?_⟩
  rw [integral_sub (ht.const_mul _) (hs.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,hEq]
  dsimp [a,b]
  rw [NNReal.coe_sub hst]
  rw [show ((t:ℝ)-(s:ℝ))*(X.ψ θ-q) =
      -(q*(t:ℝ))+(q*(s:ℝ))+((t:ℝ)-(s:ℝ))*X.ψ θ by ring,Real.exp_add,Real.exp_add]
  simp only [F,Real.exp_neg]
  field_simp [Real.exp_ne_zero (q*(s:ℝ)),Real.exp_ne_zero (q*(t:ℝ))]

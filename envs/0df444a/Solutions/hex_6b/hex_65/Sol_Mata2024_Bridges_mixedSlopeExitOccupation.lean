-- Prove2me | solution 1 for Mata2024.Bridges.mixedSlopeExitOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.464388+00:00
-- url     : https://prove2.me/submissions/c2693658-b050-4869-9548-a3d38f116499

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_9f.hex_18.Thm_Mata2024_Bridges_clippedPayoffSlopeEndpoints
import Theorems.hex_28.hex_59.Thm_Mata2024_Bridges_leftSlopeFromLeft
import Theorems.hex_63.hex_bb.Thm_Mata2024_Bridges_exitOccupationAffineBounded
import Theorems.hex_31.hex_23.Thm_Mata2024_Bridges_exitOccupationCongrOnPositive
import Theorems.hex_c2.hex_08.Thm_Mata2024_Bridges_exitOccupationLeftRightSlopeAgreement
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b x r β : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hx : 0 < x)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (p : ℝ) (hp : p∈Icc 0 1) :
    exitOccupation M α b x (fun y => β*α-r*mixedSlope w p y) =
      β*α*exitOccupation M α b x (fun _ => 1)-r*exitOccupation M α b x (rightSlope w) := by
  let R (p y : ℝ) := mixedSlope w p y
  let l (p y : ℝ) := β*α-r*R p y
  obtain ⟨hm0,hm1,hB0,hB1,hAff,_,_⟩ :=
    Mata2024.Bridges.clippedPayoffSlopeEndpoints α r β hr w hw
      (Mata2024.Bridges.leftSlopeFromLeft w (β*α/r) hw.1 hw.2.2.1 hw.2.2.2.1)
  have he (u y : ℝ) : R u y = (β*α-l u y)/r := by
    dsimp [l]
    field_simp [hr.ne']
    ring
  have hb (u : ℝ) (h : ∀ y, ‖l u y‖ ≤ β*α) (y : ℝ) : ‖R u y‖ ≤ (2*β*α)/r := by
    rw [he,norm_div,Real.norm_eq_abs r,abs_of_pos hr]
    refine (div_le_div_of_nonneg_right ?_ hr.le)
    have H := norm_sub_le (β*α) (l u y)
    rw [Real.norm_eq_abs (β*α),abs_of_nonneg (mul_nonneg hβ.le hα.le)] at H
    linarith [h y]
  have hMr0 : Measurable (R 0) := by
    rw [show R 0 = (fun y => (β*α-l 0 y)/r) from funext (he 0)]
    exact (measurable_const.sub hm0).div_const r
  have hMr1 : Measurable (R 1) := by
    rw [show R 1 = (fun y => (β*α-l 1 y)/r) from funext (he 1)]
    exact (measurable_const.sub hm1).div_const r
  have hR (p y : ℝ) : R p y=(1-p)*R 0 y+p*R 1 y := by
    have H := hAff p y
    change l p y = (1-p)*l 0 y+p*l 1 y at H
    rw [he p,he 0,he 1,H]
    ring
  have hP : Measurable (R p) := by
    rw [show R p = _ from funext (hR p)]
    exact (hMr0.const_mul (1-p)).add (hMr1.const_mul p)
  let C := (2*β*α)/r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBound (y : ℝ) : ‖R p y‖ ≤ C := by
    rw [hR]
    calc
      ‖(1-p)*R 0 y+p*R 1 y‖ ≤ ‖(1-p)*R 0 y‖+‖p*R 1 y‖ := norm_add_le _ _
      _ = (1-p)*‖R 0 y‖+p*‖R 1 y‖ := by
        rw [norm_mul,norm_mul,Real.norm_eq_abs (1-p),Real.norm_eq_abs p,
          abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg hp.1]
      _ ≤ (1-p)*C+p*C := add_le_add (mul_le_mul_of_nonneg_left (hb 0 hB0 y) (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left (hb 1 hB1 y) hp.1)
      _ = C := by ring
  have hL : exitOccupation M α b x (R 0)=exitOccupation M α b x (rightSlope w) :=
    Mata2024.Bridges.exitOccupationCongrOnPositive M hM α b x hx _ _ (fun y hy => by
      simp [R,mixedSlope,not_le.mpr (mem_Ioi.mp hy)])
  have hR' : exitOccupation M α b x (R 1)=exitOccupation M α b x (rightSlope w) := by
    rw [Mata2024.Bridges.exitOccupationCongrOnPositive M hM α b x hx _ (leftSlope w)
      (fun y hy => by simp [R,mixedSlope,not_le.mpr (mem_Ioi.mp hy)])]
    exact (Mata2024.Bridges.exitOccupationLeftRightSlopeAgreement M hM α b x (β*α/r)
      hα hx.le w hw.2.2.1 hw.2.2.2.1).symm
  have hP' : exitOccupation M α b x (R p)=exitOccupation M α b x (rightSlope w) := by
    rw [show R p = _ from funext (hR p),
      Mata2024.Bridges.exitOccupationAffineBounded M α b x C hα hC _ _ hMr0 hMr1
        (hb 0 hB0) (hb 1 hB1) (1-p) p,hL,hR']
    ring
  have heq := Mata2024.Bridges.exitOccupationAffineBounded M α b x (max 1 C) hα
    (zero_le_one.trans (le_max_left _ _)) (fun _ => 1) (R p) measurable_const hP
    (fun _ => by simpa using (le_max_left (1:ℝ) C)) (fun y => (hBound y).trans (le_max_right _ _))
    (β*α) (-r)
  have HH : (fun y => β*α-r*mixedSlope w p y) = (fun y => β*α*1+(-r)*R p y) := by
    funext y
    dsimp [R]
    ring
  rw [HH,heq,hP']
  ring

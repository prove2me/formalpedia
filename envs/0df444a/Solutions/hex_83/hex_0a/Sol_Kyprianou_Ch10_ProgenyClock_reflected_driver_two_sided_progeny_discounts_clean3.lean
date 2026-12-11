-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T20:00:55.660235+00:00
-- url     : https://prove2.me/submissions/a702e5eb-fe21-4d73-a6a7-6acd85ae0c31

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean2
-- Original card          : Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean
-- Original proof         : submission 023b143e-3391-4d4c-a66f-a4eae3c602ee by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_e9.hex_2e.Thm_Kyprianou_Ch10_ProgenyClock_restricted_progeny_discount_real_integral
import Theorems.hex_da.hex_e9.Thm_Kyprianou_Ch10_ProgenyClock_reflected_branching_exponent_exceeds_level_after_largest_root
import Theorems.hex_bd.hex_22.Thm_Kyprianou_Ch10_ProgenyClock_continuous_q_scale_matches_reflected_chapter_eight
import Theorems.hex_68.hex_7d.Thm_Kyprianou_Ch10_ProgenyClock_reflected_scale_companion_agrees_with_branching_scale
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_00.hex_c7.Thm_Kyprianou_Ch10_Exercise102Repair_actual_reflected_chapter_eight_model_clean3
import Theorems.hex_9f.hex_18.Thm_Kyprianou_Ch10_Bridges_reflectedStrictPassageTimes
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a)
    (W : Time → ℝ) (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hU : Measurable (firstAbove X (a : ℝ))) (hN : Measurable (firstBelow X 0)) :
    ((∫⁻ w in {w | firstAbove X (a : ℝ) w < firstBelow X 0 w},
        extendedProgenyLaplace q (firstAbove X (a : ℝ) w) ∂X.law (x : ℝ)).toReal =
      scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in {w | firstBelow X 0 w < firstAbove X (a : ℝ) w},
        extendedProgenyLaplace q (firstBelow X 0 w) ∂X.law (x : ℝ)).toReal =
      W (a-x) / W a) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  have hxR : 0 < (x : ℝ) := NNReal.coe_pos.mpr hx
  have hxaR : (x : ℝ) ≤ a := NNReal.coe_le_coe.mpr hxa
  have haR : 0 < (a : ℝ) := hxR.trans_le hxaR
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  obtain ⟨D,ψ₀,_,hD,hψ₀,_,hPar₀⟩ :=
    Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean3 X T hX hJ hL hk hg (x : ℝ)
  obtain ⟨ψ,V,hψ,hV,_,_,_,hExit⟩ := Kyprianou.Ch08.StageB.source_result8_1_v2 Ω P D
  have hPar (θ : ℝ) (hθ : 0 ≤ θ) : ψ θ = Mechanism.psi T θ.toNNReal :=
    ((hψ θ 1 hθ zero_lt_one).2.trans (hψ₀ θ 1 hθ zero_lt_one).2.symm).trans (hPar₀ θ hθ)
  have hVq := hV (q : ℝ) q.coe_nonneg
  have hDom := Kyprianou.Ch10.ProgenyClock.reflected_branching_exponent_exceeds_level_after_largest_root T ψ q hPar hg hVq.1
  have hScale := Kyprianou.Ch10.ProgenyClock.continuous_q_scale_matches_reflected_chapter_eight T ψ (V q) q hPar hDom hVq W hW hc
  have hW0 : V (q : ℝ) ((a : ℝ)-(x : ℝ)) = W (a-x) := by
    rw [hScale _ (sub_nonneg.mpr hxaR),← NNReal.coe_sub hxa,Real.toNNReal_coe]
  have hWa : V (q : ℝ) (a : ℝ) = W a := by
    rw [hScale _ haR.le,Real.toNNReal_coe]
  have hZ0 : Zscale (q : ℝ) (V q) ((a : ℝ)-(x : ℝ)) = scaleZ q W (a-x) := by
    rw [← NNReal.coe_sub hxa]
    exact Kyprianou.Ch10.ProgenyClock.reflected_scale_companion_agrees_with_branching_scale q (a-x) (V q) W hScale
  have hZa := Kyprianou.Ch10.ProgenyClock.reflected_scale_companion_agrees_with_branching_scale q a (V q) W hScale
  have hStart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton (x : ℝ)))).mpr
      (X.initial (x : ℝ))
  have hPaths : ∀ᵐ w ∂P,
      tauPlus (shifted D.X ((a : ℝ)-(x : ℝ))) (a : ℝ) w = firstBelow X 0 w ∧
      tauMinus (shifted D.X ((a : ℝ)-(x : ℝ))) 0 w = firstAbove X (a : ℝ) w := by
    filter_upwards [hStart] with w hw
    have hShift : ∀ t : Time, shifted D.X ((a : ℝ)-(x : ℝ)) t w = (a : ℝ)-X.path t w := by
      intro t
      unfold shifted
      rw [hD,hw]
      ring
    obtain ⟨hp,hm⟩ := Kyprianou.Ch10.Bridges.reflectedStrictPassageTimes X (a : ℝ) 0 (a : ℝ) w
    have hPlus : tauPlus (shifted D.X ((a : ℝ)-(x : ℝ))) (a : ℝ) w =
        tauPlus (fun t w => (a : ℝ)-X.path t w) (a : ℝ) w := by
      unfold tauPlus
      simp only [hShift]
    have hMinus : tauMinus (shifted D.X ((a : ℝ)-(x : ℝ))) 0 w =
        tauMinus (fun t w => (a : ℝ)-X.path t w) 0 w := by
      unfold tauMinus
      simp only [hShift]
    exact ⟨hPlus.trans (by simpa only [sub_zero] using hm),
      hMinus.trans (by simpa only [sub_self] using hp)⟩
  have hForm := (hExit (q : ℝ) ((a : ℝ)-(x : ℝ)) (a : ℝ)
    q.coe_nonneg haR (by linarith)).2
  rw [hW0,hWa,hZ0,hZa] at hForm
  constructor
  · rw [Kyprianou.Ch10.ProgenyClock.restricted_progeny_discount_real_integral P q _ _ hU (measurableSet_lt hU hN)]
    rw [mul_comm (W (a-x)) (scaleZ q W a), ← hForm.2]
    unfold downBeforeUpExpectation
    apply integral_congr_ae
    filter_upwards [hPaths] with w hw
    rw [hw.1,hw.2]
    by_cases h : firstAbove X (a : ℝ) w < firstBelow X 0 w
    · rw [indicator_of_mem (show w ∈ {v | firstAbove X (a : ℝ) v < firstBelow X 0 v} from h)]
      exact (if_pos h).symm
    · rw [indicator_of_notMem (show w ∉ {v | firstAbove X (a : ℝ) v < firstBelow X 0 v} from h)]
      exact (if_neg h).symm
  · rw [Kyprianou.Ch10.ProgenyClock.restricted_progeny_discount_real_integral P q _ _ hN (measurableSet_lt hN hU)]
    rw [← hForm.1]
    unfold upBeforeDownExpectation
    apply integral_congr_ae
    filter_upwards [hPaths] with w hw
    rw [hw.1,hw.2]
    by_cases h : firstBelow X 0 w < firstAbove X (a : ℝ) w
    · rw [indicator_of_mem (show w ∈ {v | firstBelow X 0 v < firstAbove X (a : ℝ) v} from h)]
      exact (if_pos h).symm
    · rw [indicator_of_notMem (show w ∉ {v | firstBelow X 0 v < firstAbove X (a : ℝ) v} from h)]
      exact (if_neg h).symm


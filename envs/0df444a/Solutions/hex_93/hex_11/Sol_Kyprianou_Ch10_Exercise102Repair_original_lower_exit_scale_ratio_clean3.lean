-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:57:39.001171+00:00
-- url     : https://prove2.me/submissions/b960fbe2-6625-454b-8f75-49282adbecfc

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean2
-- Original card          : Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean
-- Original proof         : submission 765f75ef-acee-490c-97c0-f2f1e91c505c by WillR (see the second-generation card)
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

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_00.hex_c7.Thm_Kyprianou_Ch10_Exercise102Repair_actual_reflected_chapter_eight_model_clean3
import Theorems.hex_18.hex_f7.Thm_Kyprianou_Ch10_Exercise102Repair_mechanism_phi_zero_and_positive
import Theorems.hex_e2.hex_00.Thm_Kyprianou_Ch10_Exercise102Repair_continuous_zero_scale_matches_chapter_eight
import Theorems.hex_9f.hex_18.Thm_Kyprianou_Ch10_Bridges_reflectedStrictPassageTimes
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction firstAbove firstBelow)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (y z : ℝ) (hyx : y < (x : ℝ)) (hxz : (x : ℝ) < z)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W)
    (hE : MeasurableSet {w | firstBelow X y w < firstAbove X z w}) :
    X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
      ENNReal.ofReal (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y))) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  let E := {w | firstBelow X y w < firstAbove X z w}
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  obtain ⟨D,ψ₀,V₀,hD,hψ₀,_,hPar₀⟩ :=
    Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean3 X T hX hJ hL hk hg (x : ℝ)
  obtain ⟨ψ,V,hψ,hV,_,_,_,hExit⟩ := Kyprianou.Ch08.StageB.source_result8_1_v2 Ω P D
  have hPar (θ : ℝ) (hθ : 0 ≤ θ) : ψ θ = Mechanism.psi T (Real.toNNReal θ) :=
    ((hψ θ 1 hθ zero_lt_one).2.trans (hψ₀ θ 1 hθ zero_lt_one).2.symm).trans (hPar₀ θ hθ)
  obtain ⟨hΦ,hpos⟩ := Kyprianou.Ch10.Exercise102Repair.mechanism_phi_zero_and_positive T hk hg hs ψ hPar (hV 0 le_rfl).1
  have hm := Kyprianou.Ch10.Exercise102Repair.continuous_zero_scale_matches_chapter_eight
    T ψ (V 0) hPar hΦ hpos (hV 0 le_rfl) W hW hc
  have hStart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton (x : ℝ)))).mpr (X.initial (x : ℝ))
  have hTwo := (hExit 0 (z-(x : ℝ)) (z-y) le_rfl (sub_pos.mpr (hyx.trans hxz)) (by linarith)).2.1
  have hInt : upBeforeDownExpectation P D.X 0 (z-(x : ℝ)) (z-y) = (P E).toReal := by
    unfold upBeforeDownExpectation
    have H : (fun w => if tauPlus (shifted D.X (z-(x : ℝ))) (z-y) w <
         tauMinus (shifted D.X (z-(x : ℝ))) 0 w
       then discountedAt 0 (tauPlus (shifted D.X (z-(x : ℝ))) (z-y) w) else 0)
        =ᵐ[P] E.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hStart] with w hw
      have hShift : ∀ t : Time, shifted D.X (z-(x : ℝ)) t w = z-X.path t w := by
        intro t
        unfold shifted
        rw [hD,hw]
        ring
      have hPlus :
          tauPlus (shifted D.X (z-(x : ℝ))) (z-y) w =
          tauPlus (fun t w => z-X.path t w) (z-y) w := by
        unfold tauPlus
        simp only [hShift]
      have hMinus :
          tauMinus (shifted D.X (z-(x : ℝ))) 0 w =
          tauMinus (fun t w => z-X.path t w) (z-z) w := by
        unfold tauMinus
        simp only [hShift,sub_self]
      obtain ⟨hU,hL'⟩ := Kyprianou.Ch10.Bridges.reflectedStrictPassageTimes X z y z w
      rw [hPlus,hMinus,hU,hL']
      split
      · rename_i ho
        rw [indicator_of_mem (show w ∈ E from ho)]
        have hne : (firstBelow X y w : WithTop Time) ≠ ⊤ := ne_top_of_lt ho
        obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hne
        change discountedAt 0 (firstBelow X y w : WithTop Time) = 1
        rw [← hr]
        simp [discountedAt]
      · rename_i ho
        rw [indicator_of_notMem (show w ∉ E from ho)]
    rw [integral_congr_ae H,integral_indicator hE,integral_const]
    simp [measureReal_def,E]
  rw [hInt,hm _ (sub_nonneg.mpr hxz.le),hm _ (sub_nonneg.mpr (hyx.trans hxz).le)] at hTwo
  exact (ENNReal.ofReal_toReal (measure_ne_top P E)).symm.trans (congrArg ENNReal.ofReal hTwo)

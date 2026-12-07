-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_actual_levy_scale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:47:30.499847+00:00
-- url     : https://prove2.me/submissions/189e08bd-cc39-4171-aca6-af7ee4a445b1

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_fb.hex_59.Thm_Kyprianou_Ch10_SupremumRepair_reflected_zero_root_agreement
import Theorems.hex_d3.hex_11.Thm_Kyprianou_Ch10_SupremumRepair_chapter_eight_zero_scale_is_branching_scale
import Theorems.hex_7d.hex_b7.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_from_chapter_eight_scale_ratio

import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_45.hex_ff.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_i_v2
import Theorems.hex_82.hex_77.Thm_Kyprianou_Ch10_Exercise102Repair_actual_reflected_chapter_eight_model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows IsScaleFunction upcross extinction scaleZ)
theorem solution
    {Ω : Type} [MeasurableSpace Ω] {ΩX : Type} [MeasurableSpace ΩX]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hFinite : ∀ (x a : Time), 0 < x → x ≤ a → ∀ W : Time → ℝ,
      Continuous W → IsScaleFunction T 0 W → 0 < W a →
      (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a)
    (x : Time) (hx : 0 < x) :
    Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended (Progeny.rightmostRoot (Mechanism.psi T) * (x : Mass)) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  have hJ : Measurable (fun p : Time × ΩX => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  obtain ⟨D,ψ₀,_,_,hp₀,_,hPar₀⟩ :=
    Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model X T hX hJ hL hk hg (x : ℝ)
  obtain ⟨ψ,V,hp,hV,_,_,_,hExit⟩ := Kyprianou.Ch08.StageB.source_result8_1_v2 ΩX P D
  have hPar (θ : ℝ) (hθ : 0 ≤ θ) : ψ θ = Mechanism.psi T (Real.toNNReal θ) :=
    ((hp θ 1 hθ zero_lt_one).2.trans (hp₀ θ 1 hθ zero_lt_one).2.symm).trans (hPar₀ θ hθ)
  obtain ⟨r,hRoot,hPhi,_⟩ := Kyprianou.Ch10.SupremumRepair.reflected_zero_root_agreement
    T hk hg ψ hPar (hV 0 le_rfl).1
  let W : Time → ℝ := fun t => V 0 (t : ℝ)
  have ⟨hC,hW⟩ := Kyprianou.Ch10.SupremumRepair.chapter_eight_zero_scale_is_branching_scale T hk ψ (V 0) hPar (hV 0 le_rfl)
  have hLimit := (Kyprianou.Ch08.StageB.part_exercise8_5_i_v2 ΩX P D ψ V hp hV).2.2 0 (x : ℝ) le_rfl
  rw [hPhi] at hLimit
  rw [hRoot]
  refine Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_chapter_eight_scale_ratio
    Y x W (V 0) r (fun y hy => ?_) hLimit (fun n => ?_)
  · change V 0 y = V 0 (y.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hy]
  · have hxa : x ≤ x + (n : Time) := le_add_of_nonneg_right zero_le
    have ha : 0 < (x + (n : Time) : Time) := hx.trans_le hxa
    exact hFinite x _ hx hxa W hC hW ((hExit 0 0 ((x+n : Time) : ℝ) le_rfl
      (NNReal.coe_pos.mpr ha) (x+n).coe_nonneg).1)


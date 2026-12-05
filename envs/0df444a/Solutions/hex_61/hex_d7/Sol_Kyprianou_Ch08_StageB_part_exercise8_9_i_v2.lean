-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_9_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:47.908467+00:00
-- url     : https://prove2.me/submissions/8cc6df36-7d5e-417c-b515-248047505f2b

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_9f.hex_b4.Thm_Kyprianou_Ch08_StageB_actualCompetingComponentWholePathsIndependentV1
import Theorems.hex_de.hex_bd.Thm_Kyprianou_Ch08_StageB_originalCompetingComponentsAvramJointFiltrationV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_1d.hex_d1.Thm_Kyprianou_Ch08_StageB_componentClaimPrePostCongrPathV1
import Theorems.hex_20.hex_a3.Thm_Kyprianou_Ch08_StageB_labelledClaimMeasureFromKilledOccupationV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open AvramDividend.Classical MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution : exercise8_9_i := by
  classical
  intro Ω mΩ P hP D n C T ψ W hC hDrift hψ hW i x hx A hA
  have hI := actualCompetingComponentWholePathsIndependentV1 P D n C T hC
  obtain ⟨F,B,hB,hTrip⟩ := originalCompetingComponentsAvramJointFiltrationV1 P D n C T hC hI
  have hBI : iIndepFun (fun j w t => (B j).X t w) P := by
    apply hI.congr
    intro j
    filter_upwards [hB] with w hw
    exact (funext (hw j)).symm
  let C' : CompetingRiskPathData Ω n :=
    ⟨fun t w => ∑ j, (B j).X t w, fun j => (B j).X, fun _ _ => rfl⟩
  have hAE : ∀ᵐ w ∂P, (∀ t, C'.total t w = C.total t w) ∧
      (∀ j t, C'.component j t w = C.component j t w) := by
    filter_upwards [hB] with w hw
    refine ⟨fun t => ?_,hw⟩
    simp only [C',C.pathSum,hw]
  have hAE' : ∀ᵐ w ∂P, ∀ t, C'.total t w = D.X t w := by
    filter_upwards [hAE] with w h
    intro t
    rw [h.1 t,hC.1]
  have hY : ∀ᵐ w ∂P, ∀ t, shifted C'.total x t w = shifted D.X x t w := by
    filter_upwards [hAE'] with w hw
    intro t
    simp only [shifted,hw]
  let ρ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (killedHalflineDensity ψ 0 (W 0) x y)
  have hS0 := hW 0 le_rfl
  have hW0 : Measurable (W 0) := by
    have he : (Ici (0 : ℝ)).piecewise (W 0) (fun _ => 0) = W 0 := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [Set.piecewise, if_pos (show y ∈ Ici (0 : ℝ) from hy)]
      · rw [Set.piecewise, if_neg (show y ∉ Ici (0 : ℝ) from hy), hS0.2.1 y (lt_of_not_ge hy)]
    rw [← he]
    exact hS0.2.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ici
  have hρ : Measurable ρ := by
    unfold ρ killedHalflineDensity
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id) |>.mul measurable_const
      |>.sub (hW0.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  let U := ((volume : Measure ℝ).restrict (Ici 0)).withDensity ρ
  obtain ⟨U₀,hU₀,hEq⟩ := source_result8_8_v2 Ω P D ψ W hψ hW 0 x le_rfl hx
  have hU : IsHalflineKilledResolvent P (shifted C'.total x) 0 U := by
    constructor
    · exact le_rfl
    · intro J hJ
      have hm (t : ℝ≥0) :
          P {w | (t : WithTop ℝ≥0) < tauMinus (shifted D.X x) 0 w ∧ shifted D.X x t w ∈ J} =
            P {w | (t : WithTop ℝ≥0) < tauMinus (shifted C'.total x) 0 w ∧ shifted C'.total x t w ∈ J} := by
        apply measure_congr
        filter_upwards [hY] with w hw
        apply propext
        change (_ ∧ _) ↔ (_ ∧ _)
        simp only [tauMinus,hw]
      rw [← show U₀ = U from hEq, hU₀.2 J hJ]
      simp only [hm]
  haveI : SigmaFinite (T i).levyMeasure := (T i).levyMeasure_isLevyMeasure.sigmaFinite
  haveI : SFinite (B i).ν := (hTrip i).1.symm ▸ (inferInstance : SFinite (T i).levyMeasure)
  have hR := labelledClaimMeasureFromKilledOccupationV1 P n B hBI i x A hA ρ hρ hU
  have hEvt :
      P {w | ComponentClaimPrePost n C i x A w} =
        P {w | ComponentClaimPrePost n C' i x A w} := by
    apply measure_congr
    filter_upwards [hAE] with w hw
    apply propext
    exact componentClaimPrePostCongrPathV1 n C C' i x A w
      (fun t => (hw.1 t).symm) (fun t => (hw.2 i t).symm)
  rw [hEvt]
  change P {w | ComponentClaimPrePost n C' i x A w} =
    ∫⁻ y in Ici (0 : ℝ), ρ y * (T i).levyMeasure {z : ℝ | (y,y+z) ∈ A ∧ y+z<0} ∂volume
  rw [← (hTrip i).1]
  exact hR

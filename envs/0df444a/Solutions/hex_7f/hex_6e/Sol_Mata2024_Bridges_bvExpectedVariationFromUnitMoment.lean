-- Prove2me | solution 1 for Mata2024.Bridges.bvExpectedVariationFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:03:32.292143+00:00
-- url     : https://prove2.me/submissions/9c1778a5-d86b-416b-9cb2-bad05eefff28

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_bvLinearIncrementMoment
import Theorems.hex_27.hex_e9.Thm_Noba2021_Bridges_expectedVariationDyadic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (hBV : BV M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, eVariationOn (fun s => M.X s ω) (Icc 0 t) ∂P) ≤ (t:ℝ≥0∞)*C := by
  let S := {z : ℝ | |z| < 1}
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hc : Sᶜ = {z : ℝ | 1 ≤ |z|} := by ext z; simp [S,not_lt]
  have hbig := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M hM
  have hν : Integrable (fun z : ℝ => |z|) M.ν := by
    refine ⟨measurable_abs.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall abs_nonneg)).mpr ?_⟩
    rw [← Measure.restrict_add_restrict_compl (μ := M.ν) hSm,lintegral_add_measure,hc]
    exact ENNReal.add_lt_top.mpr ⟨hBV.2,hbig⟩
  obtain ⟨C,hC,hinc⟩ := Noba2021.Bridges.bvLinearIncrementMoment M hBV.1 hν
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hrc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => M.X s ω) (Ici t) t := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    exact fun t => (ho t).1
  refine ⟨C,hC,fun t => Noba2021.Bridges.expectedVariationDyadic M.X P t C hrc hm ?_⟩
  intro s u hsu
  let D (ω : Ω) := M.X u ω - M.X s ω
  have hD : Measurable D := (hm u).sub (hm s)
  have he := (M.levy.stationary_increments s (u-s)).map_eq
  change P.map (fun ω => M.X (s+(u-s)) ω - M.X s ω) =
    P.map (fun ω => M.X (u-s) ω - M.X 0 ω) at he
  rw [add_tsub_cancel_of_le hsu,M.levy.start_zero] at he
  simp only [sub_zero] at he
  have hMap : P.map D = P.map (M.X (u-s)) := he
  have hme : Measurable (fun z : ℝ => ENNReal.ofReal |z|) := measurable_abs.ennreal_ofReal
  simp_rw [edist_dist,Real.dist_eq,abs_sub_comm (a := M.X s _)]
  change (∫⁻ ω, ENNReal.ofReal |D ω| ∂P) ≤ _
  rw [← lintegral_map hme hD, hMap,lintegral_map hme (hm _)]
  exact hinc (u-s)

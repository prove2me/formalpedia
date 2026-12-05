-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualGOUFiniteStrictExitContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:43.40557+00:00
-- url     : https://prove2.me/submissions/170fce24-39ae-40eb-8ed8-b266e053a048

import Mathlib.Tactic.FieldSimp
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Theorems.hex_b2.hex_fe.Thm_Kyprianou_Ch08_StageB_strictUpperExitFiniteContactV1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y a : ℝ) (hy : y ≤ a) :
    ∀ᵐ w ∂P, GOUPath M y 0 w = y ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < GOUExit M y a w → GOUPath M y t w ≤ a) ∧
      (∀ t : ℝ≥0, GOUExit M y a w = (t : WithTop ℝ≥0) → GOUPath M y t w = a) := by
  let D := M.driver
  let c := M.meanReversion
  let ψ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  have hψ : IsLaplaceExponent (D.toData P) ψ := by
    intro β t hβ ht
    obtain ⟨hi,he⟩ := source_result81_law_positive_mgf Ω P D t β hβ
    refine ⟨hi,?_⟩
    change ψ β = Real.log (∫ w, Real.exp (β*D.X t w) ∂P)/(t : ℝ)
    rw [he,Real.log_exp]
    change ψ β = ((t : ℝ)*ψ β)/(t : ℝ)
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']
  obtain ⟨F,A,hA,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  filter_upwards [actualGOUIntegralPathwiseRepresentationV1 Ω P M,hA,D.levy.cadlag_ae]
    with w hI hAw hcad
  let J := fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ),
    c*Real.exp (c*(s.toNNReal : ℝ))*D.X s.toNNReal w
  let E := fun t : ℝ≥0 => Real.exp (-c*(t : ℝ))*(y-J t)
  have hJ : Continuous J := by
    have hi := (gouExponentialPathCorrectionCadlagV1 (fun s => D.X s w) hcad c).1
    exact (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  have hE : Continuous E := by
    have he : Continuous (fun s : ℝ≥0 => Real.exp (-c*(s : ℝ))) := by fun_prop
    exact he.mul (continuous_const.sub hJ)
  have hEq (t : ℝ≥0) : GOUPath M y t w = A.X t w + E t := by
    unfold GOUPath
    rw [hI t]
    change Real.exp (-c*(t : ℝ))*(y+(Real.exp (c*(t : ℝ))*D.X t w-J t)) =
      A.X t w + E t
    have hExp : Real.exp (-c*(t : ℝ))*Real.exp (c*(t : ℝ)) = 1 := by
      rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
    unfold E
    rw [hAw t]
    calc
      _ = (Real.exp (-c*(t:ℝ))*Real.exp (c*(t:ℝ)))*D.X t w +
        Real.exp (-c*(t:ℝ))*(y-J t) := by ring
      _ = _ := by rw [hExp,one_mul]
  have hInit : GOUPath M y 0 w = y := by
    rw [hEq 0,A.X_zero w]
    simp [E,J]
  have hr (t : ℝ≥0) : ContinuousWithinAt (fun s => GOUPath M y s w) (Ici t) t := by
    simp_rw [hEq]
    exact (A.rightCont w t).add hE.continuousWithinAt
  have hj (t : ℝ≥0) (ht : 0 < t) : ∃ l : ℝ,
      Tendsto (fun s => GOUPath M y s w) (𝓝[<] t) (𝓝 l) ∧ GOUPath M y t w ≤ l := by
    obtain ⟨l,hl⟩ := A.leftLim w t ht
    refine ⟨l+E t, ?_, ?_⟩
    · simp_rw [hEq]
      exact hl.add (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · rw [hEq]
      exact add_le_add (A.noPosJumps w t l ht hl) le_rfl
  have hc := strictUpperExitFiniteContactV1 (fun t => GOUPath M y t w) a (by rw [hInit]; exact hy) hr hj
  exact ⟨hInit,hc⟩

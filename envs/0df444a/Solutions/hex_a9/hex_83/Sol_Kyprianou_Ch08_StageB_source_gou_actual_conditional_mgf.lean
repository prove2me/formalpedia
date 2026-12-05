-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_actual_conditional_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:32.510666+00:00
-- url     : https://prove2.me/submissions/e5e554bb-3aec-4820-816e-d4bf0d1072f6

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_ef.hex_93.Thm_Kyprianou_Ch08_StageB_source_gou_Ito_exponential_moment
import Theorems.hex_35.hex_af.Thm_Kyprianou_Ch08_StageB_source_gou_actual_affine_shift
import Theorems.hex_85.hex_bf.Thm_Kyprianou_Ch08_StageB_source_gou_conditional_mgf_factor

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure) :
    (∀ (t : ℝ≥0) (v : ℝ), 0 < v →
      Integrable (fun w => Real.exp (v*GOUPath M y t w)) P) ∧
    (∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), MeasurableSet[M.filtration s] B →
      ∀ v : ℝ, 0 < v →
        let r := M.meanReversion
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        let A := fun z : ℝ => (1/r) * (∫ u in (0 : ℝ)..z, ψ u/u)
        (∫ w in B, Real.exp (v*GOUPath M y t w) ∂P) =
          Real.exp (A v-A (c*v)) *
            ∫ w in B, Real.exp ((c*v)*GOUPath M y s w) ∂P) := by
  let r := M.meanReversion
  let A := fun z : ℝ => (1/r) * (∫ u in (0 : ℝ)..z, ψ u/u)
  have hUn t v hv := Kyprianou.Ch08.StageB.source_gou_Ito_exponential_moment
    P M ψ hψ hLog t v hv
  refine ⟨?_,?_⟩
  · intro t v hv
    have h := (hUn t v hv).1.const_mul (Real.exp (v*Real.exp (-r*(t:ℝ))*y))
    convert h using 1
    funext w
    rw [← Real.exp_add]
    dsimp only [GOUPath,r]
    congr 1
    ring
  · intro s t hst B hB v hv
    let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
    let K := fun f : ℝ≥0 → ℝ =>
      c * limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n (t-s) ())
    have hK := Kyprianou.Ch08.StageB.source_gou_actual_affine_shift P M s t hst y
    have hP := Kyprianou.Ch08.StageB.source_gou_conditional_mgf_factor
      P M y s t B hB c v K hK.1 hK.2.2
    have hKE : (∫ w, Real.exp (v*K (fun u => M.driver.X u w)) ∂P) =
        Real.exp (A v-A (c*v)) := by
      have h := (hUn (t-s) v hv).2
      dsimp only at h
      rw [NNReal.coe_sub hst] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [hK.2.1] with w hw
      change Real.exp (v*K (fun u => M.driver.X u w)) =
        Real.exp (v*c*M.stochasticIntegral (t-s) w)
      change K (fun u => M.driver.X u w) = c*M.stochasticIntegral (t-s) w at hw
      rw [hw,mul_assoc]
    rw [hKE] at hP
    exact hP.trans (mul_comm _ _)

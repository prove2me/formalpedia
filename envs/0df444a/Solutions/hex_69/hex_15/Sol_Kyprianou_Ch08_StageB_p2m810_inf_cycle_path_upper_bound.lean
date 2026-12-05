-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:19.345628+00:00
-- url     : https://prove2.me/submissions/679fbac6-a55c-4d79-b5bb-075837ee6722

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_83.hex_a8.Thm_Kyprianou_Ch08_StageB_sourceInfimumCycleDiscountBoundsV1
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q x a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (ε : ℝ) (hε : 0 < ε) (hεa : ε < a) :
    let C := fun (b : ℝ) (ω : Ω) =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if u < v then discountedAt q u else
        if v < u then discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
        else 0
    let F := ∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P
    x ≤ a-ε → F ≤ ∫ ω, C (a-ε) ω ∂P := by
  intro C F hbound
  exact (sourceInfimumCycleDiscountBoundsV1 Ω P D q x a ε (a-ε) hq ha hx hxa hε
    (by linarith) hbound).2 (by linarith)

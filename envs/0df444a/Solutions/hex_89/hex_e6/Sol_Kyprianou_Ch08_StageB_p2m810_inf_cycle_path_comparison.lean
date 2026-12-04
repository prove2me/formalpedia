-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_comparison
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T17:31:20.279654+00:00
-- url     : https://prove2.me/submissions/e41dadea-bcc6-4fef-a161-753be90dbf25
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_1e.hex_8f.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_path_lower_bound
import Theorems.hex_69.hex_15.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_path_upper_bound
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x ≤ a →
      ∀ ε : ℝ, 0 < ε → ε < a →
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
      (∫ ω, C a ω ∂P) ≤ F ∧
        (x ≤ a-ε → F ≤ ∫ ω, C (a-ε) ω ∂P) := by
  intro Ω mΩ P hP D ψ W hψ hW q x a hq ha hx hxa ε hε hεa
  constructor
  · exact Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_lower_bound
      Ω P D ψ W hψ hW q x a hq ha hx hxa ε hε hεa
  · exact Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_upper_bound
      Ω P D ψ W hψ hW q x a hq ha hx hxa ε hε hεa

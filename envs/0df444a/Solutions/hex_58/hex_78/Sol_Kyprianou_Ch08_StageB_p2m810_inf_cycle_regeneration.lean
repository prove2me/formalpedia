-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_inf_cycle_regeneration
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:18:23.691076+00:00
-- url     : https://prove2.me/submissions/cde4a170-5568-45ee-96aa-1ee336f3d589
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ff.hex_9e.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_lower_restart_factor
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_dc.hex_6b.Thm_Kyprianou_Ch08_StageB_source_result81_measurable_ruin_path_reward
import Theorems.hex_9f.hex_fd.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_upper_branch_integrable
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
      ∀ ε b : ℝ, 0 < ε → 0 < b → x ≤ b →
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
      (∫ ω, C b ω ∂P) =
        upBeforeDownExpectation P D.X q (x+ε) (b+ε) +
        downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
  intro Ω mΩ P hP D ψ W hψ hW q x a hq ha hx hxa ε b hε hb hxb
  let cycle : Ω → ℝ := fun ω =>
    let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
    let v := tauMinus (shifted D.X (x+ε)) 0 ω
    let r : ℝ≥0 := match v with
      | ⊤ => 0
      | (s : ℝ≥0) => s
    if u < v then discountedAt q u else
      if v < u then
        discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
      else 0
  change (∫ ω, cycle ω ∂P) =
    upBeforeDownExpectation P D.X q (x+ε) (b+ε) +
      downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
        (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P)
  let upper : Ω → ℝ := fun ω =>
    if tauPlus (shifted D.X (x+ε)) (b+ε) ω <
        tauMinus (shifted D.X (x+ε)) 0 ω
    then discountedAt q (tauPlus (shifted D.X (x+ε)) (b+ε) ω)
    else 0
  let lower : Ω → ℝ := fun ω =>
    let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
    let v := tauMinus (shifted D.X (x+ε)) 0 ω
    let r : ℝ≥0 := match v with
      | ⊤ => 0
      | (s : ℝ≥0) => s
    if v < u then
      discountedAt q v *
        discountedAt q (reflectedInfExit
          (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
    else 0
  have hupper : Integrable upper P := by
    simpa [upper] using p2m810_inf_cycle_upper_branch_integrable
      Ω P D q x ε b hq hε hb hxb
  have hchild := p2m810_inf_cycle_lower_restart_factor
    Ω P D ψ W hψ hW q x a hq ha hx hxa ε b hε hb hxb
  have hlower : Integrable lower P := hchild.1
  have hsplit : ∀ ω, cycle ω = upper ω + lower ω := by
    intro ω
    dsimp [cycle, upper, lower]
    by_cases hu : tauPlus (shifted D.X (x+ε)) (b+ε) ω <
        tauMinus (shifted D.X (x+ε)) 0 ω
    · simp [hu, not_lt_of_ge hu.le]
    · by_cases hv : tauMinus (shifted D.X (x+ε)) 0 ω <
          tauPlus (shifted D.X (x+ε)) (b+ε) ω
      · simp [hu, hv]
      · have heq : tauPlus (shifted D.X (x+ε)) (b+ε) ω =
            tauMinus (shifted D.X (x+ε)) 0 ω :=
          le_antisymm (le_of_not_gt hv) (le_of_not_gt hu)
        simp [hu, hv, heq]
  have hupper_eq : (∫ ω, upper ω ∂P) =
      upBeforeDownExpectation P D.X q (x+ε) (b+ε) := by
    rfl
  have hlower_eq : (∫ ω, lower ω ∂P) =
      downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
        (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
    exact hchild.2
  have hCint : (∫ ω, cycle ω ∂P) = ∫ ω, upper ω + lower ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hsplit)
  rw [hCint, integral_add hupper hlower, hupper_eq, hlower_eq]

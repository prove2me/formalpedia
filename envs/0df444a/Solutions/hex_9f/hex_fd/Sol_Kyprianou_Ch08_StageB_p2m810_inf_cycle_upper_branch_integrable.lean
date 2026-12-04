-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_inf_cycle_upper_branch_integrable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:41:18.90616+00:00
-- url     : https://prove2.me/submissions/46a24e85-2a95-4095-8802-fe3c3661a73e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ff.hex_9e.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_lower_restart_factor
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_dc.hex_6b.Thm_Kyprianou_Ch08_StageB_source_result81_measurable_ruin_path_reward
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
open Kyprianou.Ch08.StageB
theorem solution
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (q x ε b : ℝ) (hq : 0 ≤ q) (hε : 0 < ε)
    (hb : 0 < b) (hxb : x ≤ b) :
    Integrable
      (fun ω =>
        if tauPlus (shifted D.X (x+ε)) (b+ε) ω <
            tauMinus (shifted D.X (x+ε)) 0 ω
        then discountedAt q (tauPlus (shifted D.X (x+ε)) (b+ε) ω)
        else 0) P := by
  let upper : Ω → ℝ := fun ω =>
    if tauPlus (shifted D.X (x+ε)) (b+ε) ω <
        tauMinus (shifted D.X (x+ε)) 0 ω
    then discountedAt q (tauPlus (shifted D.X (x+ε)) (b+ε) ω)
    else 0
  have hclock := source_result81_strict_exit_clocks_aemeasurable Ω P D
    (x+ε) (b+ε)
  have hd := (source_result81_measurable_ruin_path_reward q (b+ε) hq).1
  have hbdisc := (source_result81_measurable_ruin_path_reward q (b+ε) hq).2.1
  let clockPayoff : (WithTop ℝ≥0 × WithTop ℝ≥0) → ℝ := fun z =>
    if z.1 < z.2 then discountedAt q z.1 else 0
  have hclockPayoff : Measurable clockPayoff := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hd.comp measurable_fst
    · exact measurable_const
  have hupperAM : AEMeasurable upper P := by
    have hclockProd : AEMeasurable
        (fun ω => (tauPlus (shifted D.X (x+ε)) (b+ε) ω,
          tauMinus (shifted D.X (x+ε)) 0 ω)) P := by
      rcases hclock.1 with ⟨u, hu, hu_eq⟩
      rcases hclock.2 with ⟨v, hv, hv_eq⟩
      refine ⟨fun ω => (u ω, v ω), ?_, ?_⟩
      · fun_prop
      filter_upwards [hu_eq, hv_eq] with ω huω hvω
      exact Prod.ext huω hvω
    dsimp [upper, clockPayoff]
    convert hclockPayoff.comp_aemeasurable hclockProd using 1
    funext ω
    rfl
  have hupper : Integrable upper P := by
    refine (integrable_const (1 : ℝ)).mono' hupperAM.aestronglyMeasurable ?_
    filter_upwards with ω
    have hh := hbdisc (tauPlus (shifted D.X (x+ε)) (b+ε) ω)
    change ‖upper ω‖ ≤ 1
    dsimp [upper]
    split_ifs <;> simp [abs_of_nonneg hh.1] <;> exact hh.2
  simpa [upper]

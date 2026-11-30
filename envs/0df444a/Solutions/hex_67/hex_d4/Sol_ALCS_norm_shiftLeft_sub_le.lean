-- Prove2me | solution 1 for ALCS.norm_shiftLeft_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:25.698725+00:00
-- url     : https://prove2.me/submissions/f43d9ef0-f7e8-49a5-8262-3e9489d936c5

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_3e.hex_d7.Thm_ALCS_zeroExt_of_nonneg
public import Theorems.hex_d8.hex_75.Thm_ALCS_shiftLeft_ae
public import Theorems.hex_c8.hex_73.Thm_ALCS_translateLp_ae

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}
namespace ALCS
theorem _root_.solution (a : ℝ) (u : Lp U p muPlus) :
    ‖shiftLeft a u - u‖ ≤ ‖translateLp u a - translateLp u 0‖ := by
  have hae : ⇑(shiftLeft a u - u) =ᵐ[muPlus] ⇑(translateLp u a - translateLp u 0) := by
    have a1 := Lp.coeFn_sub (shiftLeft a u) u
    have a2 := shiftLeft_ae a u
    have a3 := ae_restrict_of_ae (s := Set.Ici (0 : ℝ))
      (Lp.coeFn_sub (translateLp u a) (translateLp u 0))
    have a4 := ae_restrict_of_ae (s := Set.Ici (0 : ℝ)) (translateLp_ae u a)
    have a5 := ae_restrict_of_ae (s := Set.Ici (0 : ℝ)) (translateLp_ae u 0)
    have a6 : ∀ᵐ s ∂muPlus, s ∈ Set.Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
    filter_upwards [a1, a2, a3, a4, a5, a6] with s e1 e2 e3 e4 e5 hs
    rw [e1, Pi.sub_apply, e2, e3, Pi.sub_apply, e4, e5]
    simp only [Function.comp_apply, translation_apply, zero_add,
      zeroExt_of_nonneg (⇑u) (Set.mem_Ici.1 hs)]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
end ALCS

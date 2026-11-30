-- Prove2me | solution 1 for ALCS.norm_toLp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:27.075647+00:00
-- url     : https://prove2.me/submissions/3afedf5b-757c-4d52-82e0-af204cbfcb32

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_2a.hex_2f.Thm_ALCS_lp_norm_le

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
namespace ALCS
theorem _root_.solution {f : ℝ → U} (hf : MemLp f ∞ muPlus)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  apply lp_norm_le hC
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]
  exact hb t
end ALCS

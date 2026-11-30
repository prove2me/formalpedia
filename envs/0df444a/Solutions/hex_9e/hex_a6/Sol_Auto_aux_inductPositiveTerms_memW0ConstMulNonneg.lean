-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.memW0ConstMulNonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:20:00.725561+00:00
-- url     : https://prove2.me/submissions/76fc1acb-e4d9-4cf8-9612-61862a7c9ec6

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : MemW0 f) (c : ℝ) (hc : 0 ≤ c) :
    MemW0 (fun x => c * f x) := by
  let hcont : Continuous (fun x : E => c * f x) := hf.1.const_mul c
  refine ⟨hcont, ?_⟩
  have hscalar : Integrable (fun x : E => c * wienerEnvelope f 1 x) := hf.2.const_mul c
  refine hscalar.mono_nonneg (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun x => aux_wienerEnvelope_nonneg hcont zero_le_one x)
    (ae_of_all _ fun x => ?_)
  unfold wienerEnvelope
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨z, hz, rfl⟩
  change |c * f (x + z)| ≤ c *
    sSup ((fun w : E => |f (x + w)|) '' Metric.closedBall 0 1)
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (aux_norm_le_wienerEnvelope_of_mem_closedBall hf.1
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)) hc
end Auto.aux_inductPositiveTerms

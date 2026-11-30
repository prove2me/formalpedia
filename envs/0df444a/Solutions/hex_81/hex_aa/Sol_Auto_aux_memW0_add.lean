-- Prove2me | solution 1 for Auto.aux_memW0_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:27.27293+00:00
-- url     : https://prove2.me/submissions/5e4c8475-75f2-4bd7-8432-745535a0563c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x + g x) := by
  let hcont : Continuous (fun x : E => f x + g x) := hf.1.add hg.1
  refine ⟨hcont, ?_⟩
  have hsum : Integrable (fun x : E => wienerEnvelope f 1 x + wienerEnvelope g 1 x) :=
    hf.2.add hg.2
  refine hsum.mono_nonneg (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun x => aux_wienerEnvelope_nonneg hcont zero_le_one x)
    (ae_of_all _ fun x => ?_)
  unfold wienerEnvelope
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨z, hz, rfl⟩
  change ‖f (x + z) + g (x + z)‖ ≤
    sSup ((fun w : E => ‖f (x + w)‖) '' closedBall 0 1) +
      sSup ((fun w : E => ‖g (x + w)‖) '' closedBall 0 1)
  calc
    ‖f (x + z) + g (x + z)‖ ≤ ‖f (x + z)‖ + ‖g (x + z)‖ := norm_add_le _ _
    _ ≤ sSup ((fun w : E => ‖f (x + w)‖) '' closedBall 0 1) +
        sSup ((fun w : E => ‖g (x + w)‖) '' closedBall 0 1) :=
      add_le_add
        (aux_norm_le_wienerEnvelope_of_mem_closedBall hf.1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
        (aux_norm_le_wienerEnvelope_of_mem_closedBall hg.1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
end Auto

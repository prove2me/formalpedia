-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_memW0_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:06:13.584196+00:00
-- url     : https://prove2.me/submissions/eafa96fb-1e60-42c6-bce0-6d5a2cbf7e57

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℂ) (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x + g x) := by
  let hcont : Continuous (fun x : ℝ => f x + g x) := hf.1.add hg.1
  refine ⟨hcont, ?_⟩
  have hsum : Integrable (fun x : ℝ => wienerEnvelope f 1 x + wienerEnvelope g 1 x) :=
    hf.2.add hg.2
  refine hsum.mono_nonneg (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun x => aux_wienerEnvelope_nonneg hcont zero_le_one x)
    (ae_of_all _ fun x => ?_)
  unfold wienerEnvelope
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨z, hz, rfl⟩
  change ‖f (x + z) + g (x + z)‖ ≤
    sSup ((fun w : ℝ => ‖f (x + w)‖) '' Metric.closedBall 0 1) +
      sSup ((fun w : ℝ => ‖g (x + w)‖) '' Metric.closedBall 0 1)
  calc
    ‖f (x + z) + g (x + z)‖ ≤ ‖f (x + z)‖ + ‖g (x + z)‖ := norm_add_le _ _
    _ ≤ sSup ((fun w : ℝ => ‖f (x + w)‖) '' Metric.closedBall 0 1) +
        sSup ((fun w : ℝ => ‖g (x + w)‖) '' Metric.closedBall 0 1) :=
      add_le_add
        (aux_norm_le_wienerEnvelope_of_mem_closedBall hf.1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
        (aux_norm_le_wienerEnvelope_of_mem_closedBall hg.1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
end Auto

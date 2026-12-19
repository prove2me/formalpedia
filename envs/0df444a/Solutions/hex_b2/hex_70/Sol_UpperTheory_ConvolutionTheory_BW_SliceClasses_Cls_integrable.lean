-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.SliceClasses.Cls.integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:53:29.496348+00:00
-- url     : https://prove2.me/submissions/d03e20e6-a943-4ba9-8e2d-f9dbc1552900

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_a3.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.ConstTermSmooth UpperTheory.V.Cm
open scoped ContDiff
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (p : Y → GA E a) (w : Y → ℂ)
variable {ν p w} {Gd : Sm E a → Prop} [IsFiniteMeasure ν]
namespace UpperTheory.ConvolutionTheory.BW.SliceClasses
namespace Cls
theorem _root_.solution (h : Cls ν p w Gd) {F : Sm E a} (hF : Gd F) (g : GA E a) :
    Integrable (fun y => F.1 (p y * g) * w y) ν := by
  obtain ⟨C, hC⟩ := h.bdd F hF {g} isCompact_singleton
  exact Integrable.of_bound (h.meas F hF g) C (.of_forall fun y => hC y g rfl)
end Cls
end UpperTheory.ConvolutionTheory.BW.SliceClasses

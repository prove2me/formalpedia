-- Prove2me | solution 1 for GlobalTheory.LeviChern.levi_const_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:08:58.183056+00:00
-- url     : https://prove2.me/submissions/286779a2-bc59-49ad-9581-9ae7751c0730

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChart
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviChern
namespace GlobalTheory.LeviChern
theorem _root_.solution {ι : Type} [Fintype ι] (c : ℝ) (f : (ι → ℂ) → ℝ) (z w : ι → ℂ) :
    levi (fun x => c + f x) z w = levi f z w := by
  unfold levi
  have : fderiv ℝ (fun x => c + f x) = fderiv ℝ f := funext fun _ => fderiv_const_add _
  rw [this]
end GlobalTheory.LeviChern

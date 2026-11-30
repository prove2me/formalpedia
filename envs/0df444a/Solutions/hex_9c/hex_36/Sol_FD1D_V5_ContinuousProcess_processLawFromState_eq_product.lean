-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processLawFromState_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:48:26.231393+00:00
-- url     : https://prove2.me/submissions/1de8b25d-f44e-4414-b787-b06a5aa76943

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_a0.hex_68.Thm_FD1D_V5_ContinuousProcess_processLawFrom_eq_product

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (s₀ : SpatialState m) (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLawFromState (L := L) s₀ a fallback t =
      (spatialLawFromState (L := L) s₀ a fallback t).prod noiseLaw := by
  exact processLawFrom_eq_product (Measure.dirac s₀) a fallback t
end FD1D.V5.ContinuousProcess

-- Prove2me | solution 1 for GlobalTheory.SecForm.DdcLoc.contDiffAt_dbar_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:34.695482+00:00
-- url     : https://prove2.me/submissions/c91ca084-563e-4b3b-9c6c-7a1a8e339bb3

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcLoc
open Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {z : E}
namespace GlobalTheory.SecForm.DdcLoc
theorem _root_.solution {u : E → ℂ} {j k : WithTop ℕ∞} (hu : ContDiffAt ℝ k u z)
    (hjk : j + 1 ≤ k) (ξ : E) : ContDiffAt ℝ j (fun x => dbar u x ξ) z :=
  MContDiffAt.mdbar (A := fun x => (of fun _ _ => u x : Matrix Unit Unit ℂ)) (fun _ _ => hu) hjk ξ () ()
end GlobalTheory.SecForm.DdcLoc

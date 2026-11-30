-- Prove2me | solution 1 for GlobalTheory.ThetaUnfold.continuous_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:30:21.114974+00:00
-- url     : https://prove2.me/submissions/b99c3332-71f1-4746-b2ce-1f2a77b237ab

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
open GlobalTheory.CuspRep
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
namespace GlobalTheory.ThetaUnfold
theorem _root_.solution (y : Fin a → Ad E) : Continuous fun g : GA E a => y ᵥ* g.val :=
  continuous_const.matrix_vecMul Units.continuous_val
end GlobalTheory.ThetaUnfold

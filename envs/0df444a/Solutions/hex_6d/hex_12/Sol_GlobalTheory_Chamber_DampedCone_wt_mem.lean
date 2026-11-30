-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:22:25.695309+00:00
-- url     : https://prove2.me/submissions/79ea981f-720d-441e-b9f3-0b84bd703be9

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_Chamber_DampedCone_vec_mem
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_Chamber_DampedCone_pr_mem
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P Q : Finset (SV k)} (e : Q ⊆ P) {u : SV k} (hu : u ∈ P) : wt Q u ∈ aP P :=
  sub_mem (vec_mem hu) (vecSpan_mono e (pr_mem _ _))
end GlobalTheory.Chamber.DampedCone

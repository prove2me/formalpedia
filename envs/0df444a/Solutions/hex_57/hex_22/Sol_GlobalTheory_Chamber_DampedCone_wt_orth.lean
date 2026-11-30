-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wt_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:21.582799+00:00
-- url     : https://prove2.me/submissions/5c3b380d-5dc2-4eff-96c1-160a0a0df4a6

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_Chamber_DampedCone_vec_mem
import Theorems.hex_db.hex_37.Thm_GlobalTheory_Chamber_DampedCone_wt_inner
import Theorems.hex_b3.hex_da.Thm_GlobalTheory_Chamber_DampedCone_mem_orth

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
theorem _root_.solution (Q : Finset (SV k)) (u : SV k) : wt Q u ∈ (aP Q)ᗮ := mem_orth fun _ hq => wt_inner u (vec_mem hq)
end GlobalTheory.Chamber.DampedCone

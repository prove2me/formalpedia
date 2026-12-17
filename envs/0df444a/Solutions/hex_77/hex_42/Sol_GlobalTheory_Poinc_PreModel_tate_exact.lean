-- Prove2me | solution 1 for GlobalTheory.Poinc.PreModel.tate_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:06.511137+00:00
-- url     : https://prove2.me/submissions/6cab4ee7-ead1-496e-bcff-695dd350d178

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsUnitTermZero
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_Poinc_PreModel_isClassSum_lim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.PreModel
open TateSys
namespace GlobalTheory.Poinc.PreModel
theorem _root_.solution (N : ℕ) : VSys.tate.pre.Exact N := fun y κ c => ⟨_, isClassSum_lim _ y N κ c⟩
end GlobalTheory.Poinc.PreModel

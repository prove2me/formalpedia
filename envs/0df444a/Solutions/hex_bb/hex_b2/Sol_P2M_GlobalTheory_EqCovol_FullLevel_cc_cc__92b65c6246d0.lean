-- Prove2me | solution 1 for P2M_GlobalTheory_EqCovol_FullLevel_cc_cc__92b65c6246d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:05:46.395337+00:00
-- url     : https://prove2.me/submissions/9c3f8e7f-5159-4c48-804c-4a296682d3ff

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_08.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.FullLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.EqCovol.FullLevel
theorem _root_.solution (a : E) : cc (cc a) = a := IsCMField.complexConj_apply_apply E a
end GlobalTheory.EqCovol.FullLevel

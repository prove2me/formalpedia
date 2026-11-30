-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Lim__o0_cont_3e725e277bdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:07.643591+00:00
-- url     : https://prove2.me/submissions/84e6f338-bac0-467d-833d-99a8c5203e14

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {l : ℕ} [Fact l.Prime] {L : Loc}
open UpperTheory.V.Pa.Lim
variable {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)
namespace UpperTheory.V.Pa.Lim
theorem _root_.solution : Continuous Λ.πo0 := (Λ.πo_cont.comp continuous_subtype_val).subtype_mk _
end UpperTheory.V.Pa.Lim

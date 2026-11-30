-- Prove2me | solution 1 for UpperTheory.V.Pa.TWQuot.proL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:12.062721+00:00
-- url     : https://prove2.me/submissions/f410c7b2-c88a-49ad-9213-60ab45ee93a9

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
open UpperTheory.V.Pa.TWQuot
variable {G0 : Glob l L} {T : TWGrp G0} (Q : TWQuot T)
namespace UpperTheory.V.Pa.TWQuot
theorem _root_.solution : Q.grp.ProL := ⟨Q.pl0, Q.plN⟩
end UpperTheory.V.Pa.TWQuot

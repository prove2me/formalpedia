-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_TWQuot_comm__09aec2402b8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:29.189658+00:00
-- url     : https://prove2.me/submissions/78c30dae-b214-420e-b082-a0f70e0454ae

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
theorem _root_.solution (N : ℕ) (a : (T.GN N).G₀) : (Q.h' N).p₀ ((Q.gN N).p₀ a) = Q.g0.p₀ ((T.h N).p₀ a) :=
  Subtype.ext (Q.comm N a)
end UpperTheory.V.Pa.TWQuot

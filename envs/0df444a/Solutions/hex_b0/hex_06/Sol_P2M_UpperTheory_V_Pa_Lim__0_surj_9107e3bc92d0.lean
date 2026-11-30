-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Lim__0_surj_9107e3bc92d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:48.842554+00:00
-- url     : https://prove2.me/submissions/29f7f0a7-d964-4c7b-8772-afc49808a91e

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
theorem _root_.solution (N : ℕ) : Function.Surjective (Λ.π0 N) := fun g => by
  obtain ⟨a, ha⟩ := Λ.π_surj N g
  exact ⟨⟨a, (Λ.η_π N a).symm.trans (by rw [ha]; exact g.2)⟩, Subtype.ext ha⟩
end UpperTheory.V.Pa.Lim

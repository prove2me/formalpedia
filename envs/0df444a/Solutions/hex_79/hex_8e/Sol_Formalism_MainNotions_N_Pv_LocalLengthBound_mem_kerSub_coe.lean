-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.mem_kerSub_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:41:26.71867+00:00
-- url     : https://prove2.me/submissions/f7d8a69a-f6de-4661-92ba-fc606512234d

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_d3.hex_8a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (A : Submodule O FF) {M : Type} [AddCommGroup M] [Module O M]
    (w : ↥A →ₗ[O] M) (Y : Submodule O M) (x : ↥A) :
    (x : FF) ∈ kerSub A w Y ↔ w x ∈ Y := by
  rw [mem_kerSub]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound

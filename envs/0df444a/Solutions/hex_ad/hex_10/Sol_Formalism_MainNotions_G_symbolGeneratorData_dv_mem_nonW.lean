-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_mem_nonW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:09.673065+00:00
-- url     : https://prove2.me/submissions/31b622c9-464d-45ef-997a-3d16ef7e5c7a

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j y : ℤ) : y ∈ nonW F j ↔ y ∈ F.letters j ∧ F.fr (j - 1) (r - 1) < y := by
  unfold nonW
  rw [Finset.mem_filter]
  unfold Frames.IsW
  rw [not_le]
end Formalism.MainNotions.G.symbolGeneratorData

-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:51.34023+00:00
-- url     : https://prove2.me/submissions/fa0726ea-35bf-41a0-a222-dc5ed0721026

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_2a.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_mem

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
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) (i : Fin (Mj F j)) (h : ¬ F.IsW j (eL F j i)) : eL F j i ∈ nonW F j := by
  unfold nonW
  exact Finset.mem_filter.2 ⟨dv_eL_mem F j i, h⟩
end Formalism.MainNotions.G.symbolGeneratorData

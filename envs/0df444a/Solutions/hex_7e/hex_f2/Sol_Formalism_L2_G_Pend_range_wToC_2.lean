-- Prove2me | solution 2 for Formalism.L2.G.Pend.range_wToC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:00:16.554705+00:00
-- url     : https://prove2.me/submissions/ff8a881c-aa4c-47ed-a9eb-3aa76afe8587

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_ed.hex_1d.Thm_Formalism_L2_G_Pend_wToC_mem_Wp
import Theorems.hex_fe.hex_88.Thm_Formalism_L2_G_Pend_Wp_le_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution : Set.range (wToC p) = (Formalism.MainNotions.GL3Theta.Wp p : Set ℂ_[p]) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact wToC_mem_Wp p x
  · intro hy
    exact Wp_le_range p hy
end Formalism.L2.G.Pend

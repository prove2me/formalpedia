-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.Gam_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:40:04.42189+00:00
-- url     : https://prove2.me/submissions/7d57f1f4-f71d-4a0a-a545-a2a6b38331f7

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution {Γ K U : Subgroup G} (h : U ≤ K) (g : G) : Gam Γ U g ≤ Gam Γ K g := fun _ hx => mem_Gam.2 ⟨(mem_Gam.1 hx).1, h (mem_Gam.1 hx).2⟩
end Formalism.MainNotions.Gaps.CC.Fib

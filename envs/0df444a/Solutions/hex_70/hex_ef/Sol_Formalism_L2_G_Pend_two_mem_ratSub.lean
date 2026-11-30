-- Prove2me | solution 1 for Formalism.L2.G.Pend.two_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:18:55.340638+00:00
-- url     : https://prove2.me/submissions/60244130-7306-495a-af68-13ad71d19af8

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne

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
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution : (2 : PowerSeries ℂ_[p]) ∈ ratSub p := by
  have := Subring.add_mem _ (Subring.one_mem (ratSub p)) (Subring.one_mem _)
  rwa [one_add_one_eq_two] at this
end Formalism.L2.G.Pend

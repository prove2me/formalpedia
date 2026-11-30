-- Prove2me | solution 1 for Formalism.L2.G.Pend.dX_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:21:47.151532+00:00
-- url     : https://prove2.me/submissions/9e399c5d-0ba6-4c45-b3d1-6986d034a64a

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_61.hex_f5.Thm_Formalism_L2_G_Pend_mem_ratSub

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
theorem _root_.solution {f : PowerSeries ℂ_[p]} (hf : f ∈ ratSub p) : dX f ∈ ratSub p := by
  rw [mem_ratSub] at hf ⊢
  intro n
  obtain ⟨z, hz⟩ := hf (n + 1)
  exact ⟨((n : K0 p) + 1) * z, by unfold dX; rw [PowerSeries.coeff_mk, map_mul, map_add, map_natCast, map_one, hz]⟩
end Formalism.L2.G.Pend

-- Prove2me | solution 1 for Formalism.L2.G.Pend.mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:25:00.748373+00:00
-- url     : https://prove2.me/submissions/524f83cc-543a-4389-866d-ff565c25d005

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
theorem _root_.solution {f : PowerSeries ℂ_[p]} : f ∈ ratSub p ↔ ∀ n, ∃ z : K0 p, k0ToC p z = PowerSeries.coeff n f := by
  constructor
  · rintro ⟨b, rfl⟩ n
    exact ⟨PowerSeries.coeff n b, (PowerSeries.coeff_map _ _ _).symm⟩
  · intro h
    choose b hb using h
    exact ⟨PowerSeries.mk b, by ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; exact hb n⟩
end Formalism.L2.G.Pend

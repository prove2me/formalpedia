-- Prove2me | solution 1 for Formalism.L2.G.Pend.inv_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:27:22.881255+00:00
-- url     : https://prove2.me/submissions/079dea02-8287-4c40-b4c9-b70e91aca4cf

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_d7.hex_a7.Thm_Formalism_L2_G_Pend_cc_map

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
theorem _root_.solution {f : PowerSeries ℂ_[p]} (hf : f ∈ ratSub p) : f⁻¹ ∈ ratSub p := by
  obtain ⟨b, rfl⟩ := hf
  refine ⟨b⁻¹, ?_⟩
  by_cases h0 : PowerSeries.constantCoeff b = 0
  · rw [PowerSeries.inv_eq_zero.2 h0, map_zero]
    symm
    rw [PowerSeries.inv_eq_zero, cc_map, h0, map_zero]
  · have h1 : PowerSeries.constantCoeff (PowerSeries.map (k0ToC p) b) ≠ 0 := by
      rw [cc_map]
      exact (map_ne_zero _).2 h0
    rw [PowerSeries.eq_inv_iff_mul_eq_one h1, ← map_mul, PowerSeries.inv_mul_cancel _ h0, map_one]
end Formalism.L2.G.Pend

-- Prove2me | solution 2 for Formalism.L2.G.Pend.C_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:13:20.817463+00:00
-- url     : https://prove2.me/submissions/72afd936-9bd0-4f38-8b8d-a5f36e930149

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_3f.hex_c2.Thm_Formalism_L2_G_Pend_mem_Wp_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap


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
theorem _root_.solution {a : ℂ_[p]} (ha : a ∈ Wp p) : algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a ∈ ratSub p := by
  obtain ⟨x, rfl⟩ := (mem_Wp_iff p a).1 ha
  exact ⟨PowerSeries.C (algebraMap (WW p) (K0 p) x), by rw [PowerSeries.map_C, witt_fraction_to_Cp_algebraMap]; rfl⟩
end Formalism.L2.G.Pend

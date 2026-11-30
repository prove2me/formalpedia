-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.u_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:51:44.43194+00:00
-- url     : https://prove2.me/submissions/c08de480-5c1e-4d7e-9f9b-cb492354aca4

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_f5.hex_a8.Thm_GlobalTheory_eventually_notMem_periodLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution {z : ℂ} (hz : z ∉ M.L.lattice) : M.u =ᶠ[𝓝 z] fun t => -M.x t / M.y t := by
  filter_upwards [GlobalTheory.eventually_notMem_periodLattice M.L hz] with t ht
  simp [Mdl.u, ht]
end GlobalTheory.MomOne.UW

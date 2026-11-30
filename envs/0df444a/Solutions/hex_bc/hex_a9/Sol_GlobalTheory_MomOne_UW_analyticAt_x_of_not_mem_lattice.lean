-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.analyticAt_x_of_not_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:48:19.261313+00:00
-- url     : https://prove2.me/submissions/9695be26-36cb-4638-86e6-d352ec06382a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow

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
theorem _root_.solution {z : ℂ} (hz : z ∉ M.L.lattice) : AnalyticAt ℂ M.x z := by
  have := M.L.analyticOnNhd_weierstrassP z hz
  show AnalyticAt ℂ (fun t => ℘[M.L] t / M.c ^ 2 - M.ι.symm (M.W.b₂ / 12)) z
  fun_prop
end GlobalTheory.MomOne.UW

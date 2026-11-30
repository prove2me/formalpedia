-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:35.725381+00:00
-- url     : https://prove2.me/submissions/88047ba5-6146-417a-b806-b8e9142cf6df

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
theorem _root_.solution (h : M.Ok) (z : ℂ) : ℘'[M.L] z =
    M.c ^ 3 * (2 * M.y z + M.ι.symm M.W.a₁ * M.x z + M.ι.symm M.W.a₃) := by
  have hc : M.c ≠ 0 := h.1
  simp only [Mdl.y]
  field_simp
  ring
end GlobalTheory.MomOne.UW

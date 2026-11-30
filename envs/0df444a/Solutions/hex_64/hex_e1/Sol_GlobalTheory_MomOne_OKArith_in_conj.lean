-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.in_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:38.668653+00:00
-- url     : https://prove2.me/submissions/7cd1d765-501d-4f79-95c7-1714f89c05f1

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_c2.hex_dc.Thm_GlobalTheory_MomOne_OKArith_conj_el

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution {d : ℕ} {α : ℂ} (ha : InOK d α) : InOK d (conj α) := by
  obtain ⟨u, v, rfl⟩ := ha
  refine ⟨u + v, -v, ?_⟩
  rw [conj_el]; push_cast; ring
end GlobalTheory.MomOne.OKArith

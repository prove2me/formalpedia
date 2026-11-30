-- Prove2me | solution 1 for GlobalTheory.LKDef.TermPair.conj_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:38.109252+00:00
-- url     : https://prove2.me/submissions/697341ce-4b93-43e2-aa71-3d21957f87b1

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_b9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatZeroFromResolutionAndGaga
import Definitions.hex_42.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairTermEqCentraliserOrbitSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.TermPair
namespace GlobalTheory.LKDef.TermPair
theorem _root_.solution {H : Type} [Group H] (K : Subgroup H) (a h k y : H) (hk : k ∈ K) :
    (a * h * k)⁻¹ * y * (a * h * k) ∈ K ↔ h⁻¹ * (a⁻¹ * y * a) * h ∈ K := by
  have e : (a * h * k)⁻¹ * y * (a * h * k) = k⁻¹ * (h⁻¹ * (a⁻¹ * y * a) * h) * k := by group
  rw [e, K.mul_mem_cancel_right hk, K.mul_mem_cancel_left (K.inv_mem hk)]
end GlobalTheory.LKDef.TermPair

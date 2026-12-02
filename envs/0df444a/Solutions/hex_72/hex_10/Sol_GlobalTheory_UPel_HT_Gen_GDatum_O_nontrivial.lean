-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.GDatum.O_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:50.203984+00:00
-- url     : https://prove2.me/submissions/49108e41-c0ed-47d6-ab54-f9c3aa499433

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct
namespace GlobalTheory.UPel.HT.Gen
namespace GDatum
theorem _root_.solution (G : GDatum) : Nontrivial G.O := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 := G.rankO
  rw [Module.finrank_zero_of_subsingleton] at h1
  have : 0 < G.m ^ 2 * Module.finrank ℚ G.F := Nat.mul_pos (pow_pos G.m_pos 2) Module.finrank_pos
  omega
end GDatum
end GlobalTheory.UPel.HT.Gen

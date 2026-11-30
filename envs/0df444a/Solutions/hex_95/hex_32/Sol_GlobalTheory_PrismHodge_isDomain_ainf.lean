-- Prove2me | solution 1 for GlobalTheory.PrismHodge.isDomain_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:22.500005+00:00
-- url     : https://prove2.me/submissions/812951d1-28f7-4dc6-998a-0d5eb97b5f76

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_PrismHodge_integers_valuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismHodge
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C] (H : IsIntegers O C)
include H
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
omit [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.PrismHodge
theorem _root_.solution : IsDomain (Ainf p O) := by
  have : IsUltrametricDist C := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : IsDomain (PreTilt O p) := PreTilt.isDomain C _ O (integers_valuation H) p
  infer_instance
end GlobalTheory.PrismHodge

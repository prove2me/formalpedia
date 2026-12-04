-- Prove2me | solution 1 for GlobalTheory.Published.CycPerfd.Model.theta_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:28.802569+00:00
-- url     : https://prove2.me/submissions/ca2ead31-48d5-4311-b0d5-0d758092d672

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CycPerfd GlobalTheory.Published.CycPerfd.Model
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.Published.CycPerfd.Model
theorem _root_.solution (S : CycPerfd p) : fontaineTheta S.R p (xi S.ε) = 0 := by
  rw [← RingHom.mem_ker, S.ker_eq]; exact Ideal.mem_span_singleton_self _
end GlobalTheory.Published.CycPerfd.Model

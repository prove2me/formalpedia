-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.theta_xiN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:16:53.180512+00:00
-- url     : https://prove2.me/submissions/ec0b7a1d-82ed-49c0-bdb8-31cd19a28a48

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
namespace GlobalTheory.PerfdLat.CycElem
theorem _root_.solution (n : ℕ) :
    fontaineTheta S.R p (xiN S n) * (zeta S.ε (n + 1) - 1) = zeta S.ε n - 1 := by
  rw [← theta_muN, ← map_mul, xiN_mul_muN, theta_muN]
end GlobalTheory.PerfdLat.CycElem

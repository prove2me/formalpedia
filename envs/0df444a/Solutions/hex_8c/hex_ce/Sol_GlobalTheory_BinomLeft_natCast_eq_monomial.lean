-- Prove2me | solution 1 for GlobalTheory.BinomLeft.natCast_eq_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:32.153039+00:00
-- url     : https://prove2.me/submissions/e123fc15-6685-4640-a531-ee52db2fb760

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomLeft
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.BinomLeft
theorem _root_.solution {σ : Type} (n : ℕ) : ((n : ℕ) : MvPowerSeries σ R) = monomial 0 (n : R) := by
  rw [monomial_zero_eq_C_apply, map_natCast]
end GlobalTheory.BinomLeft

-- Prove2me | solution 2 for GlobalTheory.T.isQuasiLogarithmModIdeal_top_linearCombination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:31.64481+00:00
-- url     : https://prove2.me/submissions/495e32b1-1d9c-476c-9b8d-9fcdd2f1a934

import Mathlib
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmModIdealTopLinearCombination
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_1b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmModIdealTopLinearCombinationStatement
import Theorems.hex_7c.hex_d9.Thm_GlobalTheory_QLog_ql_comb_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (ι : Type) [Fintype ι] (e : ι → MvPowerSeries (Fin d) Q), (∀ i, QL μ ⊤ (e i)) → ∀ w : ι → B, QL μ ⊤ (comb w e) := by
  first | exact @GlobalTheory.QLog.ql_comb_top | exact GlobalTheory.QLog.ql_comb_top | (intros; apply GlobalTheory.QLog.ql_comb_top <;> assumption)
end _root_.GlobalTheory.T

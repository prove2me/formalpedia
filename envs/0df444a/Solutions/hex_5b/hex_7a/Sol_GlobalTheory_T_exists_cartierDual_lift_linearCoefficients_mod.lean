-- Prove2me | solution 1 for GlobalTheory.T.exists_cartierDual_lift_linearCoefficients_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:31.233589+00:00
-- url     : https://prove2.me/submissions/4e4ffbcb-45b8-4aaf-afbc-5220bdcd9409

import Mathlib
import Definitions.hex_f1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDualLiftLinearCoefficientsMod
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_2f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDualLiftLinearCoefficientsModStatement
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_QLog_Chart_exists_dual_lift_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (m : Ideal O), (p : O) ∈ m → ∃ n : ℕ, ∀ u : Fin d → O, ∃ φ : G.dual.A n, ∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m := by
  first | exact @GlobalTheory.QLog.Chart.exists_dual_lift_lin | exact GlobalTheory.QLog.Chart.exists_dual_lift_lin | (intros; apply GlobalTheory.QLog.Chart.exists_dual_lift_lin <;> assumption)
end _root_.GlobalTheory.T

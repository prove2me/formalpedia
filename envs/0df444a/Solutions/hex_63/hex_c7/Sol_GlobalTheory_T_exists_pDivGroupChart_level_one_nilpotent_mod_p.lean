-- Prove2me | solution 1 for GlobalTheory.T.exists_pDivGroupChart_level_one_nilpotent_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:38.615508+00:00
-- url     : https://prove2.me/submissions/1df54af6-b9ab-46f1-b134-3ab2da9eb85b

import Mathlib
import Definitions.hex_62.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModP
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModPStatement
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_AugNil_aug_nil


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
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∃ N : ℕ, ∀ f : MvPowerSeries (Fin d) O, constantCoeff f = 0 → (p : G.A 1) ∣ c.ev 1 f ^ N := by
  first | exact @GlobalTheory.AugNil.aug_nil | exact GlobalTheory.AugNil.aug_nil | (intros; apply GlobalTheory.AugNil.aug_nil <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.ThLift.cast_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:25.829305+00:00
-- url     : https://prove2.me/submissions/0faee394-ec10-40f4-bb28-9c8efeb7c50d

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution {D M : ℕ} (h : D ∣ M) (a b : ℤ) (ha : (a : ZMod M) = b) : (a : ZMod D) = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at ha ⊢
  exact (Int.natCast_dvd_natCast.2 h).trans ha
end GlobalTheory.ThLift

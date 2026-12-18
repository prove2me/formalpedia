-- Prove2me | solution 1 for GlobalTheory.T.holds_at_bundlePoints_of_trueColumns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:31:28.137487+00:00
-- url     : https://prove2.me/submissions/edc772da-4166-4dce-ab21-193611dc0b2e

import Mathlib
import Definitions.hex_44.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstructionAtBundlePointsOfTrueColumns
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeliveryAtBundlePointsOfTrueColumnsStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_8d.hex_7c.Thm_GlobalTheory_AtG_row_aAtG_of_rowPin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd), (∀ K X f T c, Q K X f T c → (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) K X f T c) → AllBundlePointProperties.ArithmeticConditionAtBundlePoints Q Lk := by
  first | exact @GlobalTheory.AtG.row_aAtG_of_rowPin | exact GlobalTheory.AtG.row_aAtG_of_rowPin | (intros; apply GlobalTheory.AtG.row_aAtG_of_rowPin <;> assumption)
end _root_.GlobalTheory.T

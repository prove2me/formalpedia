-- Prove2me | solution 1 for GlobalTheory.AtG.row_aAtG_of_rowPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:58:44.338978+00:00
-- url     : https://prove2.me/submissions/b727db81-6311-4f7a-9ed7-915762f25c61

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_8d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundSplitPrimeStatement
import Definitions.hex_48.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationsTypePrimesOfJetTableSplitPrimeStatement
import Definitions.hex_44.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstructionAtBundlePointsOfTrueColumns
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_73.hex_77.Thm_GlobalTheory_T_atGRows_bundlePoints_of_jetSplitAmbient
import Theorems.hex_58.hex_2e.Thm_GlobalTheory_T_jetTableBound_splitPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.AtG
namespace GlobalTheory.AtG
theorem _root_.solution : ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd),
    (∀ K X f T c, Q K X f T c →
      (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) K X f T c) →
    AllBundlePointProperties.ArithmeticConditionAtBundlePoints Q Lk :=
  GlobalTheory.T.atGRows_bundlePoints_of_jetSplitAmbient GlobalTheory.T.jetTableBound_splitPrime
end GlobalTheory.AtG

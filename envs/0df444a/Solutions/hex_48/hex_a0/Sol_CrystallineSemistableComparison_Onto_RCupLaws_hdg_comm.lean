-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.hdg_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:43:24.723394+00:00
-- url     : https://prove2.me/submissions/df5cc916-e207-451f-9e90-286e6bacbbb4

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_77.hex_40.Thm_CrystallineSemistableComparison_Onto_RCupLaws_cup_comm
import Theorems.hex_99.hex_73.Thm_CrystallineSemistableComparison_ExtensionDiagram_mk_congr
import Theorems.hex_1d.hex_79.Thm_CrystallineSemistableComparison_HT_mk_congr
import Theorems.hex_5f.hex_0c.Thm_CrystallineSemistableComparison_HT_pair_mk
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {a a' c i j n : ℕ}
    (ha : a + a' = c) (ha' : a' + a = c) (h : i + j = n) (h' : j + i = n) (x : HT.Hdg q a i) (y : HT.Hdg q a' j) :
    HT.cupH q ha h x y = (-1 : ℤ) ^ (i * j) • HT.cupH q ha' h' y x :=
  cup_comm (HT.grOk (CrystallineSemistableComparison.smFun X q) ha).pair (HT.grOk (CrystallineSemistableComparison.smFun X q) ha').pair (fun T x y => by
      obtain ⟨x, hx, rfl⟩ := HT.sq_surj _ _ x
      obtain ⟨y, hy, rfl⟩ := HT.sq_surj _ _ y
      rw [HT.pair_mk, HT.pair_mk]
      exact HT.mk_congr _ _ (mul_comm _ _) _ _) h h' x y
end CrystallineSemistableComparison.Onto.RCupLaws

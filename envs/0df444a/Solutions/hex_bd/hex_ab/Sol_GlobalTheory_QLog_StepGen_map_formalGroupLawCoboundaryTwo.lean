-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.map_formalGroupLawCoboundaryTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:50.359696+00:00
-- url     : https://prove2.me/submissions/bf3389b8-dfc6-4501-8166-971724f92334

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_QLog_StepGen_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_90.hex_00.Thm_GlobalTheory_QLog_StepGen_cc_op
import Theorems.hex_2e.hex_01.Thm_GlobalTheory_QLog_StepGen_c1
import Theorems.hex_cf.hex_e3.Thm_GlobalTheory_QLog_StepGen_c2
import Theorems.hex_e5.hex_bf.Thm_GlobalTheory_QLog_StepGen_c3
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CobEdges_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_CobSymCoc_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_c3.hex_d0.Thm_GlobalTheory_CocLift_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b9.hex_6d.Thm_GlobalTheory_LawUp_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_QLog_LogLin_mvPowerSeriesMap_evalTwoGroups


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {σ τ : Type}
namespace GlobalTheory.QLog.StepGen
theorem _root_.solution (φ : R →+* S) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (h : ∀ i, constantCoeff (μ i) = 0) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    map φ (cob2 μ c) = cob2 (fun i => map φ (μ i)) (map φ c) := by
  have e1 : (fun i => map φ (x1 (R := R) (d := d) i)) = x1 := funext fun i => map_X _ _
  have e2 : (fun i => map φ (x2 (R := R) (d := d) i)) = x2 := funext fun i => map_X _ _
  have e3 : (fun i => map φ (x3 (R := R) (d := d) i)) = x3 := funext fun i => map_X _ _
  have o1 : (fun i => map φ (op μ x1 x2 i)) = op (fun i => map φ (μ i)) x1 x2 :=
    funext fun i => by unfold op; rw [mvPowerSeriesMap_evalTwoGroups φ c1 c2, e1, e2]
  have o2 : (fun i => map φ (op μ x2 x3 i)) = op (fun i => map φ (μ i)) x2 x3 :=
    funext fun i => by unfold op; rw [mvPowerSeriesMap_evalTwoGroups φ c2 c3, e2, e3]
  unfold cob2
  rw [map_sub, map_add, map_sub, mvPowerSeriesMap_evalTwoGroups φ c2 c3, mvPowerSeriesMap_evalTwoGroups φ (cc_op h c1 c2) c3,
    mvPowerSeriesMap_evalTwoGroups φ c1 (cc_op h c2 c3), mvPowerSeriesMap_evalTwoGroups φ c1 c2, o1, o2, e1, e2, e3]
end GlobalTheory.QLog.StepGen

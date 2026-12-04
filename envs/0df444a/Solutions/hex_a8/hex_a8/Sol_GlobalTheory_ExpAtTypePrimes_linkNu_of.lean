-- Prove2me | solution 1 for GlobalTheory.ExpAtTypePrimes.linkNu_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:54.261822+00:00
-- url     : https://prove2.me/submissions/08d86905-902e-46b2-b043-1e0668d4582e

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_d6.hex_7a.Thm_GlobalTheory_ExpAtTypePrimes_perGe_of_smul
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLowerBounds_T_ne_g


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
namespace GlobalTheory.ExpAtTypePrimes
theorem _root_.solution {D : D7} {L : SizeData₂ D} (X : ErrX D) (hR : LinkRam L) (hN : DV.NuDef D L) : LinkNu L := by
  intro i w hw u φ hφ F hF
  obtain ⟨a, ha, hm⟩ := hN.1 u w (hw ▸ T_ne_g X u i) φ hφ
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hm
  exact perGe_of_smul ha (hR i w hw u _ (WeilJacquetShalikaLaw.used_muAt D w) _ hm F hF)
end GlobalTheory.ExpAtTypePrimes

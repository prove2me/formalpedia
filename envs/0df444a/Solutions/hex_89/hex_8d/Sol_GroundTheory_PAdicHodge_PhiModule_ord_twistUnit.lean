-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.ord_twistUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:28.820862+00:00
-- url     : https://prove2.me/submissions/682f8ac3-eae9-410c-bafb-703b94389bad

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_89.hex_a8.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_single_alt
import Theorems.hex_17.hex_85.Thm_GroundTheory_PAdicHodge_PhiModule_coe_twistUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (c : ℤ) : Robba.ord (twistUnit (K := K) c) = -c := by
  apply Robba.ord_eq_of_norm1_eq
  rw [coe_twistUnit, Robba.gaussNorm_single_alt, norm_zpow]
end GroundTheory.PAdicHodge.PhiModule

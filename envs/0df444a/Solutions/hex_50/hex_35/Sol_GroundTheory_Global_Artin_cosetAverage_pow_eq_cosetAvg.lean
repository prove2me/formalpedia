-- Prove2me | solution 1 for GroundTheory.Global.Artin.cosetAverage_pow_eq_cosetAvg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:44.338928+00:00
-- url     : https://prove2.me/submissions/1e4cc4fb-eff8-40cb-bc16-806e40b7bd30

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Theorems.hex_d1.hex_ff.Thm_GroundTheory_Global_cosetAverage_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {G Γ : Type*} [Group G] [Group Γ]
namespace GroundTheory.Global.Artin
theorem _root_.solution (J : Subgroup G) [Fintype J] (a : G) (F : G → ℂ) (k : ℕ) :
    cosetAverage J F (a ^ k) = cosetAvg J a F k := by
  rw [cosetAverage_eq_sum, cosetAvg, zpow_natCast]
end GroundTheory.Global.Artin

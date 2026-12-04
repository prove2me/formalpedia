-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_ordB_algebraMap___pow_mul_1f56650ef575
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:18:19.397076+00:00
-- url     : https://prove2.me/submissions/50c66866-f7be-4f25-8592-562ee49898e9

import Mathlib
import Definitions.hex_0c.hex_0a.Def_GroundTheory_PAdicHodge_SlopeFiltration
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
import Theorems.hex_f1.hex_df.Thm_GroundTheory_PAdicHodge_TeichLift_nontrivial_B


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (m : ℕ) {c : T.B} (hc : c ≠ 0) :
    T.ordB (algebraMap Γ T.B T.π ^ m * c) = m + T.ordB c := by
  have h1 : algebraMap Γ T.B T.π ^ m = ((T.piB ^ (m : ℤ) : T.Bˣ) : T.B) * algebraMap Γ T.B 1 := by
    rw [map_one, mul_one, zpow_natCast, Units.val_pow_eq_pow_val, piB_val]
  have h1' : T.ordB (algebraMap Γ T.B T.π ^ m) = m := by
    rw [h1]; exact T.ordB_piB_zpow_mul _ (by rw [map_one]; exact one_ne_zero)
  have hne : algebraMap Γ T.B T.π ^ m ≠ 0 := by
    have := T.nontrivial_B
    exact ((IsLocalization.Away.algebraMap_isUnit T.π).pow m).ne_zero
  rw [T.ordB_mul hne hc, h1']
end GroundTheory.PAdicHodge.TeichLift.TeichFrob

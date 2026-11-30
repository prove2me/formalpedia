-- Prove2me | solution 1 for GlobalTheory.LTLog.constantCoeff_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:38.29692+00:00
-- url     : https://prove2.me/submissions/80d3b219-9158-4bfb-a3cc-dc0a3292ec5e

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_0f.hex_11.Thm_GlobalTheory_LTLog_coeff_eq_of_order
import Theorems.hex_fa.hex_0c.Thm_GlobalTheory_LTLog_log_spec
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
namespace GlobalTheory.LTLog
theorem _root_.solution : PowerSeries.constantCoeff (log K hπ hf) = 0 := by
  have := coeff_eq_of_order (log_spec K hπ hf).1 (e := 0) (by simp)
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
  exact this.trans PowerSeries.constantCoeff_X
end GlobalTheory.LTLog

-- Prove2me | solution 1 for GlobalTheory.LTLog.log_subst_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:51.124145+00:00
-- url     : https://prove2.me/submissions/9cd78018-4060-4113-8b5a-fa82b21312b8

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_fa.hex_0c.Thm_GlobalTheory_LTLog_log_spec
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
namespace GlobalTheory.LTLog
theorem _root_.solution :
    PowerSeries.subst (PowerSeries.map (algebraMap A K) f) (log K hπ hf) =
      PowerSeries.C (algebraMap A K π) * log K hπ hf := by
  have h := (log_spec K hπ hf).2
  rw [subst_substEach_unit, powerSeries_subst_C_mul_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_log K hπ hf))] at h
  exact h.symm
end GlobalTheory.LTLog

-- Prove2me | solution 1 for P2M_PI_IwaMeasEx_MFI_addHaar_map_mulU__389f4a1419b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:25:43.276906+00:00
-- url     : https://prove2.me/submissions/b42c969f-6c6d-470d-9040-f2af27c5678c

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Theorems.hex_83.hex_f4.Thm_PI_IwaMeasEx_MFI_char_mulU
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MFI
open MeasureTheory Measure NumberField
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf
attribute [local instance] locallyCompact_AEf
namespace PI.IwaMeasEx.MFI
theorem _root_.solution (u : (AEf I)ˣ) :
    (addHaar : Measure (AEf I)).map (mulU I u) = ENNReal.ofReal (nrmF I u)⁻¹ • addHaar := by
  have hc := addEquivAddHaarChar_smul_map (addHaar : Measure (AEf I)) (mulU I u)
  have hpos := addEquivAddHaarChar_pos (mulU I u)
  have hn := char_mulU I u
  have hm : (addHaar : Measure (AEf I)).map (mulU I u) = (addEquivAddHaarChar (mulU I u))⁻¹ • addHaar := by
    conv_rhs => rw [← hc]
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hm, ← hn, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  first
  | rfl
  | rw [ENNReal.smul_def]
end PI.IwaMeasEx.MFI

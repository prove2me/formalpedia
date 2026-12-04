-- Prove2me | solution 1 for PI.IwaMeasEx.MFI.char_mulU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:20:32.515157+00:00
-- url     : https://prove2.me/submissions/7aea9add-6f23-42b9-8d58-ef467a874c54

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Theorems.hex_e9.hex_b0.Thm_PI_IwaMeasEx_MFI_char_mulU_of_int
import Theorems.hex_d8.hex_6c.Thm_PI_IwaMeasEx_AfT_isUnit_natCast
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul
import Theorems.hex_6c.hex_8c.Thm_PI_IwaMeasEx_Nrm_nrmF_mul
import Theorems.hex_71.hex_f4.Thm_PI_IwaMeasEx_Nrm_nrmF_pos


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
theorem _root_.solution (u : (AEf I)ˣ) : (addEquivAddHaarChar (mulU I u) : ℝ) = nrmF I u := by
  obtain ⟨N, hN, hNu, -⟩ := exists_nat_two I u
  set n : (AEf I)ˣ := (AfT.isUnit_natCast I N hN).unit with hn0
  have hn : (n : AEf I) = N := IsUnit.unit_spec _
  have hnI : (n : AEf I) ∈ IntAf I.F I.E := by rw [hn]; exact natCast_mem _ _
  have hnuI : ((n * u : (AEf I)ˣ) : AEf I) ∈ IntAf I.F I.E := by rw [Units.val_mul, hn]; exact hNu
  have htr : mulU I (n * u) = (mulU I u).trans (mulU I n) := by
    refine ContinuousAddEquiv.ext fun x => ?_
    show ((n * u : (AEf I)ˣ) : AEf I) * x = (n : AEf I) * ((u : AEf I) * x)
    rw [Units.val_mul, mul_assoc]
  have e1 := char_mulU_of_int I (n * u) hnuI
  rw [htr, addEquivAddHaarChar_trans, NNReal.coe_mul, char_mulU_of_int I n hnI, nrmF_mul] at e1
  exact mul_left_cancel₀ (nrmF_pos I n).ne' ((mul_comm _ _).trans e1)
end PI.IwaMeasEx.MFI

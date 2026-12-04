-- Prove2me | solution 1 for GlobalTheory.CuspRep.Generic.whit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:29:57.191619+00:00
-- url     : https://prove2.me/submissions/4f224ed0-747c-40dd-87c7-1d65408a52d9

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodicStatement
import Definitions.hex_44.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddCharStatement
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformMirabolicInvariStatement
import Definitions.hex_fa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousUnipotentColumnWhittakerTransformStatement
import Definitions.hex_01.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformColumnLawStatement
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLawStatement
import Definitions.hex_17.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZeStatement
import Definitions.hex_92.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelicStatement
import Definitions.hex_33.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageOfIsCuspFormStatement
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZeroStatement
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitAdelicMatrixLocalComponentStatement
import Definitions.hex_b4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotentStatement
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Theorems.hex_c9.hex_c7.Thm_GlobalTheory_CuspRep_Generic_colT_smul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_80.hex_72.Thm_GlobalTheory_CuspGeneric_whit_succ
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Generic
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
namespace GlobalTheory.CuspRep.Generic
theorem _root_.solution (m : ℕ) (c : ℂ) (f : GA E a → ℂ) : whit ψ m (fun g => c * f g) = fun g => c * whit ψ m f g := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [whit_succ, whit_succ, colT_smul, ih]
end GlobalTheory.CuspRep.Generic

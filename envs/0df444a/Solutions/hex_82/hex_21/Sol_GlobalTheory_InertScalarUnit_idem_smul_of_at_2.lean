-- Prove2me | solution 2 for GlobalTheory.InertScalarUnit.idem_smul_of_at
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:52:21.163833+00:00
-- url     : https://prove2.me/submissions/52636ce9-9b8e-4302-96c6-ec94cafc7df7

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_88.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAt
import Definitions.hex_34.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantFormVanishesLagrangianTest
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalarInertPlaceInvertibleShifts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_72.hex_88.Thm_GlobalTheory_InertLagUniq_liftV_one_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertScalarUnit
open GlobalTheory.LatVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (AF F) M] (v : Pl F) (u : M)
    (hu : At (evFin F v) u) : GlobalTheory.LatVac.liftV v (1 : Fv F v) • u = u := by
  first
  | exact (GlobalTheory.InertLagUniq.liftV_one_smul v u hu)
  | (intros; exact (GlobalTheory.InertLagUniq.liftV_one_smul v u hu))
  | (apply GlobalTheory.InertLagUniq.liftV_one_smul <;> first | assumption | infer_instance)

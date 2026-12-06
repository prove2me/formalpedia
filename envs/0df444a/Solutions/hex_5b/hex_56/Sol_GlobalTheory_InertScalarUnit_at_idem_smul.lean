-- Prove2me | solution 1 for GlobalTheory.InertScalarUnit.at_idem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:42.372858+00:00
-- url     : https://prove2.me/submissions/4d79b757-1952-4faf-9cb3-e33edfec09e2

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_88.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAt
import Definitions.hex_34.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantFormVanishesLagrangianTest
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalarInertPlaceInvertibleShifts
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LatVac_at_liftV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
namespace GlobalTheory.InertScalarUnit
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (AF F) M] (v : Pl F) (z : M) :
    At (evFin F v) (GlobalTheory.LatVac.liftV v (1 : Fv F v) • z) := by
  intro u hu
  rw [smul_smul, ← smul_eq_mul, at_liftV v 1 u hu, zero_smul]
end GlobalTheory.InertScalarUnit

-- Prove2me | solution 2 for GlobalTheory.BCT.MassU.pU_finPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:49:41.361127+00:00
-- url     : https://prove2.me/submissions/ac89aa70-5392-4380-8e45-3aab0d4d1391

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_57.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_TwistedGLMassFormulaStatement
import Definitions.hex_9a.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_BCT_FinPart_pU_finPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MassU
open GlobalTheory.DefU.ClassFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution (γ : UE E n) : pU (finPt γ) = ratF E n γ.1 := by
  first
  | exact (GlobalTheory.BCT.FinPart.pU_finPt γ)
  | (intros; exact (GlobalTheory.BCT.FinPart.pU_finPt γ))
  | (apply GlobalTheory.BCT.FinPart.pU_finPt <;> first | assumption | infer_instance)

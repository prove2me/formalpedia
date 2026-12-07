-- Prove2me | solution 1 for GlobalTheory.T.conjFrameToRealLieAlgebra_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:18.249005+00:00
-- url     : https://prove2.me/submissions/48ae47e4-9c7a-433f-ba54-99ddb5b40bfe

import Mathlib
import Definitions.hex_93.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpec
import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_95.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpecStatement
import Theorems.hex_64.hex_da.Thm_GlobalTheory_AdSpan_ConjHol_ToLie_toLieC_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (R : GlobalTheory.SmoothForms.RealPoints C.θ T) (B : C.Bas), C.IsB B → ∀ Z ∈ GlobalTheory.HolRead.unitLie C.X, (∀ ρ, (GlobalTheory.AdSpan.ConjHol.toLieC C R B Z ρ).1 = B ρ * (mat Z (C.m.e ρ)).map (starRingEnd ℂ) * (B ρ)⁻¹) ∧ GlobalTheory.AdSpan.ConjHol.toLieC C R B (I • Z) = 0 := by
  first | exact @GlobalTheory.AdSpan.ConjHol.ToLie.toLieC_spec | exact GlobalTheory.AdSpan.ConjHol.ToLie.toLieC_spec | (intros; apply GlobalTheory.AdSpan.ConjHol.ToLie.toLieC_spec <;> assumption)
end _root_.GlobalTheory.T

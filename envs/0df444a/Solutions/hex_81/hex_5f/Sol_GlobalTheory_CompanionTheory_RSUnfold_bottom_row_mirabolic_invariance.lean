-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.bottom_row_mirabolic_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:54.387882+00:00
-- url     : https://prove2.me/submissions/1a865f5e-8c07-438e-afb9-efd0acb310b4

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_41.hex_7d.Thm_GlobalTheory_CompanionTheory_RSUnfold_row_dia
import Theorems.hex_c7.hex_c7.Thm_GlobalTheory_CompanionTheory_RSUnfold_bottom_row_vector_mirabolic_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
namespace GlobalTheory.CompanionTheory.RSUnfold
theorem _root_.solution (α : ℚˣ) (b : ℚ) (g : G2) : row e0 (dia2 (pp α b) * g) = row e0 g := by
  rw [row_dia, bottom_row_vector_mirabolic_fixed]
end GlobalTheory.CompanionTheory.RSUnfold

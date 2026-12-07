-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.measurable_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:33:21.148587+00:00
-- url     : https://prove2.me/submissions/2c6f48ca-c5de-4c25-b886-d7758f8f5154

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_4a.hex_21.Thm_GlobalTheory_CompanionTheory_RSUnfold_measurable_md
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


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
theorem _root_.solution : Measurable wt := (measurable_md.inv).ennreal_ofReal
end GlobalTheory.CompanionTheory.RSUnfold

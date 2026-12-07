-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BottomRowCoordinates.continuous_Dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:58.816622+00:00
-- url     : https://prove2.me/submissions/25225023-6266-4613-bba5-5bf0506648fc

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule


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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates
namespace GlobalTheory.CompanionTheory.BottomRowCoordinates
theorem _root_.solution : Continuous Dt :=
  continuous_subtype_val.comp (IdeleGroup.continuous_ideleModule.comp (AdelicGLn.continuous_det ℚ 2))
end GlobalTheory.CompanionTheory.BottomRowCoordinates

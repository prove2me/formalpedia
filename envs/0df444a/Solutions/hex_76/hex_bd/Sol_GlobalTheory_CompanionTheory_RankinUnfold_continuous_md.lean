-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.continuous_md
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:57.115743+00:00
-- url     : https://prove2.me/submissions/3a55b3cd-d5f2-4db5-9814-aac1eb460b9c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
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
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution : Continuous md :=
  continuous_subtype_val.comp IdeleGroup.continuous_ideleModule
end GlobalTheory.CompanionTheory.RankinUnfold

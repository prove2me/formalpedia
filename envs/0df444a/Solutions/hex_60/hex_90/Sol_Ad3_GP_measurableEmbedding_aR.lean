-- Prove2me | solution 1 for Ad3.GP.measurableEmbedding_aR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:16.904909+00:00
-- url     : https://prove2.me/submissions/1ae6467a-d30c-4cf5-91f3-3014c58d71a4

import Definitions.hex_25.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_49.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
import Theorems.hex_bc.hex_6a.Thm_Ad3_GP_coe_aRh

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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3 Ad3.GP
attribute [local instance] uniqueInfinitePlaceRat
namespace Ad3.GP
theorem _root_.solution : MeasurableEmbedding aR := by
  rw [← coe_aRh]
  exact aRh.measurableEmbedding
end Ad3.GP

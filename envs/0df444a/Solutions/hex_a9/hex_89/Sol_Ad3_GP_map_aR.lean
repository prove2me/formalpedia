-- Prove2me | solution 1 for Ad3.GP.map_aR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:23.661479+00:00
-- url     : https://prove2.me/submissions/37884a9c-661e-4ea8-b3d9-82c569c014a1

import Definitions.hex_25.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_49.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
import Theorems.hex_60.hex_90.Thm_Ad3_GP_measurableEmbedding_aR
import Theorems.hex_15.hex_e8.Thm_Ad3_GP_map_eRu
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
theorem _root_.solution : Measure.map aR (infiniteIdeleMeasure ℚ) = mulR := by
  have h1 : Measurable aR := measurableEmbedding_aR.measurable
  have h2 : Measurable (infiniteUnitsEquiv ℚ).symm := (infiniteUnitsEquiv ℚ).symm.continuous.measurable
  rw [infiniteIdeleMeasure, Measure.map_map h1 h2]
  have hc : aR ∘ (infiniteUnitsEquiv ℚ).symm =
      eRu ∘ (MeasurableEquiv.piUnique fun w : InfinitePlace ℚ => (w.Completion)ˣ) := by
    funext p
    exact Units.ext rfl
  rw [hc, ← Measure.map_map eRu.continuous.measurable (MeasurableEquiv.measurable _)]
  have hp := (measurePreserving_piUnique fun w : InfinitePlace ℚ => infinitePlaceUnitsMeasure w).map_eq
  convert congrArg (Measure.map eRu) hp using 2
  · exact (map_eRu).symm
end Ad3.GP

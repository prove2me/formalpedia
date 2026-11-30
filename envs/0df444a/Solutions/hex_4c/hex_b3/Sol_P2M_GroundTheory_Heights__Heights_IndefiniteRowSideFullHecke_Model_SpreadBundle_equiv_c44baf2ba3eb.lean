-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_equiv_c44baf2ba3eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:58.459143+00:00
-- url     : https://prove2.me/submissions/cd4831fd-082e-4450-b71d-124f2e919f93

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_24.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff
import Theorems.hex_84.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_along_congr_9fcdd63cf84e
import Theorems.hex_b8.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace SpreadBundle
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.Model.SpreadBundle.Statement ↔ SpreadBundle.Statement := by
  constructor
  · intro h X hX p
    obtain ⟨h1, h2⟩ := hX
    exact (SpreadBundle.along_congr X p (specZ_hom_ext _ _)).1
      ((SpreadBundle.model_iff_along X p).1 (h X (toSpecZ X) p))
  · intro h X f _ _ p
    obtain rfl := specZ_hom_ext f (toSpecZ X)
    exact (SpreadBundle.model_iff_along X p).2
      ((SpreadBundle.along_congr X p (specZ_hom_ext _ _)).2 (h X ⟨‹_›, ‹_›⟩ p))
end SpreadBundle
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model

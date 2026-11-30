-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FlatTheorem_RootDiscriminantMonotone_inhabitant_90b70f0468c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:18.184733+00:00
-- url     : https://prove2.me/submissions/c3071b36-14f1-44b5-aff7-ca73ed7f867c

import Mathlib
import Definitions.hex_a4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_FlatDegreeFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
namespace RootDiscriminantMonotone
theorem _root_.solution : Nonempty (Algebra ℚ (CyclotomicField 4 ℚ)) :=
  ⟨inferInstance⟩
end RootDiscriminantMonotone
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_cc_intCast_55abaee8717e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:41.574827+00:00
-- url     : https://prove2.me/submissions/d899d092-3f24-4373-9607-1cda6c2ef55b

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GroundTheory.Heights₂.Heights.NineStatements.Gauss
open NumberField Polynomial
open scoped Matrix ComplexConjugate
namespace GroundTheory.Heights₂.Heights.NineStatements.Gauss
theorem _root_.solution (n : ℤ) : cc (n : Em) = n := map_intCast cc n
end GroundTheory.Heights₂.Heights.NineStatements.Gauss

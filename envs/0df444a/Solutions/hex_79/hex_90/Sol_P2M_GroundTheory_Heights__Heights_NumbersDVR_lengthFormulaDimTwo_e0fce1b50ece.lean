-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_lengthFormulaDimTwo_e0fce1b50ece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:42:07.275254+00:00
-- url     : https://prove2.me/submissions/787a728e-a143-4821-aa49-ae6059abb752

import Mathlib
import Definitions.hex_ab.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Statements
import Definitions.hex_f9.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthCokerEqKerAddDimOneOrderSum
import Definitions.hex_85.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthTwoGeneratorQuotient
import Definitions.hex_70.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Length
import Theorems.hex_11.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_two_generator_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u v
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution : LengthFormulaDimTwo.Statement.{u} :=
  ReciprocityTheory.ChartRestriction.G.AI.length_two_generator_quotient
end GroundTheory.Heights₂.Heights.NumbersDVR

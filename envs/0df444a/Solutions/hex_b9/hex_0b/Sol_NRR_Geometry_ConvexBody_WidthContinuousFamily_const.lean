-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.WidthContinuousFamily.const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:20:13.633049+00:00
-- url     : https://prove2.me/submissions/f3751d20-1f13-4168-8882-82dddecf38aa

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Theorems.hex_f2.hex_24.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_support
import Theorems.hex_89.hex_44.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_const


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry.ConvexBody
namespace WidthContinuousFamily
theorem _root_.solution (K : ConvexBody E) :
    WidthContinuousFamily (fun _ : α => K) :=
  WidthContinuousFamily.of_support (SupportFunctionContinuousFamily.const K)
end WidthContinuousFamily
end NRR.Geometry.ConvexBody

-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.inR_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:00.299757+00:00
-- url     : https://prove2.me/submissions/30943f02-36b3-4017-b71c-0198076ce0ec

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (D : D7) : InR D 1 := ⟨le_rfl, by have := D.R.two_le_m; omega⟩
end GlobalTheory.RunDepth.Model

-- Prove2me | solution 2 for GlobalTheory.RunDepth.Model.numOf_aMinus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:38.177109+00:00
-- url     : https://prove2.me/submissions/46e05bc0-fed3-4339-b6ae-8a4b8eb2daa9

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
theorem solution (L : SizeData₂ D) (j : ℕ) (z : RPl D.R) (i : ℕ) :
    (numOf D L).aMinus j z i = DV.aMinusQ D j (plOf D z) i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

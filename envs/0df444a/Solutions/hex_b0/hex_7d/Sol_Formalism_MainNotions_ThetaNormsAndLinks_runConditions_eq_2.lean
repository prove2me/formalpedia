-- Prove2me | solution 2 for Formalism.MainNotions.ThetaNormsAndLinks.runConditions_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:05.46993+00:00
-- url     : https://prove2.me/submissions/c45c15ae-82da-4b41-a5b2-28205e8794ff

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
theorem solution (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd : ℝ) :
    RunConditions D L X H C2 A2 CR CT CRd = LiftErrorLocal.adm11 D L X H C2 A2 CR CT CRd := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

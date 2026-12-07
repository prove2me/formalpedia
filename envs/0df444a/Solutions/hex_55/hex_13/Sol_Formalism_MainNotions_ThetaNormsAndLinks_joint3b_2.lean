-- Prove2me | solution 2 for Formalism.MainNotions.ThetaNormsAndLinks.joint3b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:18.781041+00:00
-- url     : https://prove2.me/submissions/b59f7c05-9cf2-412f-90b1-ed06062da02a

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
theorem solution (CRd : ℝ) : CoveringRadiusFunction D X CRd = LiftErrorLocal.adm3b D X CRd := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Formalism.L2.DIV.lamVec_detShift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:32.340767+00:00
-- url     : https://prove2.me/submissions/32d5f968-f95c-41c5-b7fb-ba608d89f8aa

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K]
theorem solution : lamVec.detShift = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for GlobalTheory.T.eigencharacter_of_summand_charZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T02:20:38.297654+00:00
-- url     : https://prove2.me/submissions/c2717f99-9c01-41e0-8a1e-a1597d5a0db5

import Mathlib
import Definitions.hex_d4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigencharacterOfSummandCharZero
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_58.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigencharacterOfSummandCharZeroStatement
import Theorems.hex_44.hex_b2.Thm_GlobalTheory_eigenCharTwist_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
theorem _root_.solution : EigenCharTwist := by
  first
  | exact GlobalTheory.eigenCharTwist_holds
  | (intros; exact GlobalTheory.eigenCharTwist_holds)
  | (apply GlobalTheory.eigenCharTwist_holds <;> first | assumption | infer_instance)

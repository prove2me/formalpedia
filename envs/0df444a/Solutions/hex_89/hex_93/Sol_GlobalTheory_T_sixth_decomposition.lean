-- Prove2me | solution 1 for GlobalTheory.T.sixth_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:06.956867+00:00
-- url     : https://prove2.me/submissions/93aca4dc-232e-4d23-afc1-be928cb802a5

import Mathlib
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecompositionStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6f.hex_7c.Thm_GlobalTheory_StringDecomp_stringDecomp_holds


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : CentredStringDecomposition := by
  first | exact @GlobalTheory.StringDecomp.stringDecomp_holds | exact GlobalTheory.StringDecomp.stringDecomp_holds | (intros; apply GlobalTheory.StringDecomp.stringDecomp_holds <;> assumption)
end _root_.GlobalTheory.T

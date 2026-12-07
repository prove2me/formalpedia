-- Prove2me | solution 1 for GlobalTheory.T.local_global_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:34.622679+00:00
-- url     : https://prove2.me/submissions/bc7f9cd6-7c7b-48fc-831d-1368d8b02991

import Mathlib
import Definitions.hex_ee.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibility
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibilityStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_dd.hex_fa.Thm_GlobalTheory_StringRepresentationDecomposition_local_global_compat_of_adm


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
theorem _root_.solution : ∀ D : D7, SumRepresentations.AdmA D → LGC D := by
  first | exact @GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm | exact GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm | (intros; apply GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm <;> assumption)
end _root_.GlobalTheory.T

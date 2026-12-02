-- Prove2me | solution 1 for UpperTheory.GalN.tempo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:43:23.38516+00:00
-- url     : https://prove2.me/submissions/46e1ca57-5aca-42c7-a96d-4708df35805e

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Theorems.hex_98.hex_a6.Thm_UpperTheory_GalN_tempoA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
theorem _root_.solution {D : D7} (h : adm7 D) : AllCuspidalOpenBound D.nd D.naut := tempoA h
end UpperTheory.GalN

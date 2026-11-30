-- Prove2me | solution 1 for GlobalTheory.SixthNumerics.numerics_and_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:02.279227+00:00
-- url     : https://prove2.me/submissions/406be95c-1d7f-4497-b212-6aa78820a0a6

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StringRankOneLengthAndMultisetSumSingleton
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_SixthNumerics_numerics
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_SixthNumerics_rest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
open GlobalTheory GlobalTheory.SixthNumerics
namespace GlobalTheory.SixthNumerics
theorem _root_.solution : Numerics ∧ Rest := ⟨numerics, rest⟩
end GlobalTheory.SixthNumerics

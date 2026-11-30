-- Prove2me | solution 1 for ReciprocityTheory.Gal.isFrob_frobOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T14:48:48.532803+00:00
-- url     : https://prove2.me/submissions/e8aa2259-c879-4e77-86d3-56537b17685d

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open ReciprocityTheory ReciprocityTheory.Gal
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (Ω)
namespace ReciprocityTheory.Gal
theorem _root_.solution [IsAlgClosure F Ω] (v : HeightOneSpectrum (𝓞 F)) :
    IsFrob (placeOf Ω v) (normV v) (frobOf Ω v) := Classical.epsilon_spec (exists_isFrob (isPlaceOver_placeOf Ω v))
end ReciprocityTheory.Gal

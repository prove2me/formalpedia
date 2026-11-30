-- Prove2me | solution 1 for ReciprocityTheory.Gal.continuous_locHom
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:25:59.253331+00:00
-- url     : https://prove2.me/submissions/30a34847-9b6e-4df3-9ff8-fd1606ff8ac4

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS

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
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace ReciprocityTheory.Gal
theorem _root_.solution (A : ValuationSubring (Ω)) :
    Continuous (locHom S A) := (continuous_toGS Ω S).comp continuous_subtype_val
end ReciprocityTheory.Gal

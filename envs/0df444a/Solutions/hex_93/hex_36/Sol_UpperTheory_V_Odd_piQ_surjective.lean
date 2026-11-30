-- Prove2me | solution 1 for UpperTheory.V.Odd.piQ_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:15.375128+00:00
-- url     : https://prove2.me/submissions/c1578034-2e0e-451b-94f2-27621e803483

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern
open UpperTheory UpperTheory.V UpperTheory.V.Odd
variable {Ω : Type} [Field Ω]
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {E}
namespace UpperTheory.V.Odd
theorem _root_.solution {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) : Function.Surjective (piQ ρ) :=
  QuotientGroup.mk'_surjective _
end UpperTheory.V.Odd

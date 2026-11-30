-- Prove2me | solution 1 for UpperTheory.V.Odd.actRep_piQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:37:34.859568+00:00
-- url     : https://prove2.me/submissions/2e9e151d-096b-46aa-a702-09ffddbbe3d2

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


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
variable {Ω} [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.Odd
theorem _root_.solution (D : LData E Ω l) (e : ℤ) {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) (b : (ZMod N)ˣ) :
    actRep D e ρ (piQ ρ b) = galoisActionOnCohomology D e (ρ b).toRingEquiv := rfl
end UpperTheory.V.Odd

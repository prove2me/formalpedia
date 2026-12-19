-- Prove2me | solution 1 for GlobalTheory.KZ.zetaUr_of_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:45:22.629202+00:00
-- url     : https://prove2.me/submissions/e2758b95-91b2-4117-b25c-dbe48579c7e8

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Theorems.hex_27.hex_a4.Thm_GlobalTheory_KZ_zetaUr_of_sys
import Theorems.hex_c3.hex_f4.Thm_GlobalTheory_KZ_zetaSysU_of_halves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.KZ
namespace GlobalTheory.KZ
theorem _root_.solution (Pin : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime], ℕ → (ValuationSubring Ω) →
    R2 Ω l → Coef l → (G ℚ Ω →* (Qbar l)ˣ) → (∀ r : ℕ, (ZMod (l ^ r))ˣ → Qbar l) → (∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) → Prop)
    (hG : GlobU Pin) (hL : LocU Pin) : ZetaUr :=
  zetaUr_of_sys (zetaSysU_of_halves Pin hG hL)
end GlobalTheory.KZ

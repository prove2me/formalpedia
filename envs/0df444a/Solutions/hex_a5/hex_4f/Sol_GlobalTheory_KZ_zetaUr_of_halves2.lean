-- Prove2me | solution 1 for GlobalTheory.KZ.zetaUr_of_halves2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T15:03:25.90594+00:00
-- url     : https://prove2.me/submissions/e384d6c9-6875-4a95-9023-de9a47c0c5dc

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_f7.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaElementsUnramifiedOrdinaryOfEulerSystemInert
import Theorems.hex_4a.hex_8c.Thm_GlobalTheory_KZ_zetaElementsUnramifiedOrdinary_of_eulerSystem_inertia
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_KZ_zetaSysU_of_halves2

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
    R2 Ω l → Coef l → (G ℚ Ω → (Qbar l)ˣ) → (∀ r : ℕ, (ZMod (l ^ r))ˣ → Qbar l) → (∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) → Prop)
    (hG : ExistsZetaEulerSystemIwasawaData Pin) (hL : ZetaEulerSystemNonvanishing Pin) : ZetaUr :=
  zetaElementsUnramifiedOrdinary_of_eulerSystem_inertia (zetaSysU_of_halves2 Pin hG hL)
end GlobalTheory.KZ

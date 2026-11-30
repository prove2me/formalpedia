-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.tameChar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:37:11.642489+00:00
-- url     : https://prove2.me/submissions/9486f1b8-675c-401f-92e1-4acab117309c

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TameInertiaGen
theorem _root_.solution {A : ValuationSubring Ω} {r : Ωˣ} {N p : ℕ} (hN : N ≠ 0) (hr : (r : Ω) ^ N = p)
    (σ : Ine (F := E) A) : tameChar A hN hr σ = 1 ↔ cob σ.1 r ∈ A.principalUnitGroup :=
  QuotientGroup.eq_one_iff _
end GlobalTheory.TameInertiaGen

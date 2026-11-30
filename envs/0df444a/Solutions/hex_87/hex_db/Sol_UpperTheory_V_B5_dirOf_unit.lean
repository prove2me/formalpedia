-- Prove2me | solution 1 for UpperTheory.V.B5.dirOf_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:01.055924+00:00
-- url     : https://prove2.me/submissions/49559abe-f5fd-4833-a731-4b7f28aa6510

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.ev_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable {Γ : Type} [CommGroup Γ]
namespace UpperTheory.V.B5
theorem _root_.solution {N : ℕ} {Ω : Type} [Field Ω] (π : (ZMod N)ˣ →* Γ) (χ : Γ →* Ωˣ) (b : (ZMod N)ˣ) :
    dirOf π χ (b : ZMod N) = ((χ (π b)⁻¹ : Ωˣ) : Ω) := by
  simp [dirOf]
end UpperTheory.V.B5

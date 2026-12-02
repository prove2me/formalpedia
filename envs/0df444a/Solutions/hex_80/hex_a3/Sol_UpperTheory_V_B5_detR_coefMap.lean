-- Prove2me | solution 1 for UpperTheory.V.B5.detR_coefMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:03:28.579357+00:00
-- url     : https://prove2.me/submissions/b17186b5-5106-4a0c-b210-7953172074ad

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_32.hex_c7.Thm_UpperTheory_V_B5_detR_map
import Theorems.hex_af.hex_5f.Thm_UpperTheory_V_B5_coefMap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution [Finite Γ] (B : Type) [CommRing B] (c : Γ) (ε : ℤ) (z : MonoidAlgebra ℤ Γ) :
    detR c ε (coefMap B Γ z) = ((detR c ε z : ℤ) : B) := by
  rw [coefMap_eq, detR_map]; rfl
end UpperTheory.V.B5

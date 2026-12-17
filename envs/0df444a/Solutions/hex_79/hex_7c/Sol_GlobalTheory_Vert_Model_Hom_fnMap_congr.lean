-- Prove2me | solution 1 for GlobalTheory.Vert.Model.Hom.fnMap_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:13.895199+00:00
-- url     : https://prove2.me/submissions/3cbf90af-5ec6-4ce5-ad7d-3a217ec6b5d9

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.Vert.Model
namespace Hom
theorem _root_.solution {Z Z₁ : Model O} {f f' : Hom Z₁ Z} (e : f.f = f'.f) :
    f.fnMap = f'.fnMap := by
  cases f
  cases f'
  cases e
  rfl
end Hom
end GlobalTheory.Vert.Model

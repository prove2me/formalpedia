-- Prove2me | solution 1 for GlobalTheory.EtC.cpost_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:53:25.808977+00:00
-- url     : https://prove2.me/submissions/5c1b75cd-b3b6-46b2-b544-70768329987b

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K L M : CochainComplex C ℤ} {m n k : ℤ}
namespace GlobalTheory.EtC
theorem _root_.solution (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) :
    cpost K b m k h (CohomologyClass.mk a) = CohomologyClass.mk (zcomp a b h) := rfl
end GlobalTheory.EtC

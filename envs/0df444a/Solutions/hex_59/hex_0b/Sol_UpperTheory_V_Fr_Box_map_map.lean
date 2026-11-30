-- Prove2me | solution 1 for UpperTheory.V.Fr.Box.map_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:57.078708+00:00
-- url     : https://prove2.me/submissions/6cb8ffde-3ecc-4c1e-84c1-e9c64d941ae4

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
variable {F : Frame l k} {n : ℕ}
open UpperTheory.V.Fr.Box
variable {C C' : Type} [CommRing C] [CommRing C']
namespace UpperTheory.V.Fr.Box
theorem _root_.solution {C'' : Type} [CommRing C''] (f : C →+* C') (f' : C' →+* C'') (B : Box F n C) :
    (B.map f).map f' = B.map (f'.comp f) := rfl
end UpperTheory.V.Fr.Box

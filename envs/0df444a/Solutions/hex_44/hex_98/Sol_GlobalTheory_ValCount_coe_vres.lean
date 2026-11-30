-- Prove2me | solution 1 for GlobalTheory.ValCount.coe_vres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:16.704162+00:00
-- url     : https://prove2.me/submissions/cf7ab41d-23c8-44a7-9f82-706da3106efc

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount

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
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (φ : K →+* L) (V : ValuationSubring L) (a : V.comap φ) :
    ((vres φ V a : V) : L) = φ a := rfl
end GlobalTheory.ValCount

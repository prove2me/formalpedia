-- Prove2me | solution 1 for GlobalTheory.HeckeCorr.cosetTr_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:38.97868+00:00
-- url     : https://prove2.me/submissions/ed51c299-b566-4e29-90fd-a791c3a4c7f4

import Mathlib
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeCorr
variable {Gf : Type*} [Group Gf]
namespace GlobalTheory.HeckeCorr
theorem _root_.solution (U' U : Subgroup Gf) (g : Gf) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (x : Gf) :
    cosetTr U' U g h (x : Gf ⧸ U') = ((x * g : Gf) : Gf ⧸ U) := rfl
end GlobalTheory.HeckeCorr

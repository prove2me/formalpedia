-- Prove2me | solution 1 for Formalism.L2.Host.ide_fst_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:55:22.426509+00:00
-- url     : https://prove2.me/submissions/e3461329-e948-42d2-ae44-3d8218b5fc61

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
theorem _root_.solution {L : Type} [Field L] [NumberField L] (a b : Ideles L) (w : InfinitePlace L) :
    ((a * b : Ideles L) : AdeleRing (𝓞 L) L).1 w = (a : AdeleRing (𝓞 L) L).1 w * (b : AdeleRing (𝓞 L) L).1 w := rfl
end Formalism.L2.Host

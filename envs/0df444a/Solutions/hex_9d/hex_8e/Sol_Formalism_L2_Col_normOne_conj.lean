-- Prove2me | solution 1 for Formalism.L2.Col.normOne_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:29.906155+00:00
-- url     : https://prove2.me/submissions/4dd31f49-ff12-4965-9b16-579c5881a6cb

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {x x' : 𝓞 E} (hx : star ((x : 𝓞 E) : E) * ((x : 𝓞 E) : E) = 1)
    (hx' : ((x' : 𝓞 E) : E) = star ((x : 𝓞 E) : E)) : star ((x' : 𝓞 E) : E) * ((x' : 𝓞 E) : E) = 1 := by
  rw [hx', star_star, mul_comm, hx]
end Formalism.L2.Col

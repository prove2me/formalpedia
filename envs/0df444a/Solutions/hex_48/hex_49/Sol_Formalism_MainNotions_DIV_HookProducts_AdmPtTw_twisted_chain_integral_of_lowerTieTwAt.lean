-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPtTw.twisted_chain_integral_of_lowerTieTwAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:39:59.315942+00:00
-- url     : https://prove2.me/submissions/597b79ee-4e79-4d36-a5cc-52918c33bd93

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_fa.hex_69.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_lowerTieTwAt_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
theorem _root_.solution (h : ∀ u μ, μ ≠ D.what₂.mu0 → LowerTieTwAt D T u μ) : Formalism.MainNotions.WeightDegreeSizes.TwistedChainIntegral D T :=
  fun u μ hμ => lowerTieTwAt_integral (h u μ hμ)
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw

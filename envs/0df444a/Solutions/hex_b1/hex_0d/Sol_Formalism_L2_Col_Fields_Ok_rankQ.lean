-- Prove2me | solution 1 for Formalism.L2.Col.Fields.Ok.rankQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:34:45.821534+00:00
-- url     : https://prove2.me/submissions/13f15ac2-645e-43eb-88b2-76644358fa3b

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Fields
variable (X : Fields)
variable {X}
namespace Formalism.L2.Col.Fields
namespace Ok
theorem _root_.solution (hX : X.Ok) : Module.finrank ℚ X.E = 2 * X.f := by
  have h := Module.finrank_mul_finrank ℚ X.F X.E
  rw [hX.rankE, ← hX.card_Tau] at h
  unfold Fields.f
  rw [← h]
  ring
end Ok
end Formalism.L2.Col.Fields

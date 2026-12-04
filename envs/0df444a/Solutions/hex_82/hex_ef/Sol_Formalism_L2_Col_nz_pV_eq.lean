-- Prove2me | solution 1 for Formalism.L2.Col.nz_pV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:31.985597+00:00
-- url     : https://prove2.me/submissions/bd6200c8-53fe-4e31-8714-756a4ae9c58b

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw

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
variable (R : Ranks) (j : ℕ)
variable {R j}
namespace Formalism.L2.Col
theorem _root_.solution (h2 : j ≤ R.m) : pV R j = RowPar.pOf R j := by
  have := R.m_add_three_le_k
  unfold pV RowPar.pOf Ranks.r
  omega
end Formalism.L2.Col

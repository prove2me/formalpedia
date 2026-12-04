-- Prove2me | solution 1 for Formalism.L2.Col.nz_coarseX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:38.825882+00:00
-- url     : https://prove2.me/submissions/be934381-eb9e-46ac-87b5-b4a076f02f82

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_3b.hex_d0.Thm_Formalism_L2_Col_blkIdx_replicate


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
variable (R : Ranks)
namespace Formalism.L2.Col
theorem _root_.solution {a : ℕ} (h1 : R.r ≤ a) (h2 : a < R.N R.m - 1) :
    coarse R.r (List.replicate R.m R.t) a = (a - R.r) / R.t + 1 := by
  have hn' := rank_X'_eq R
  rw [coarse_of_le h1, blkIdx_replicate (nz_t_pos R) R.m (a - R.r) (by omega)]
end Formalism.L2.Col

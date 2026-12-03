-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgHC_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:35:07.103322+00:00
-- url     : https://prove2.me/submissions/6a535ecb-7236-4d6a-8315-5c5468cbe63b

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
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (S : RowPar R) {n : ℕ} (h : n < R.k - 1) : S.sgHC n = sh R + S.vb n := by
  unfold RowPar.sgHC RowPar.vb RowPar.sh
  rw [dif_pos h, dif_pos h]
end Formalism.L2.Col.RowPar
